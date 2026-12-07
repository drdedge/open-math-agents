#include <algorithm>
#include <array>
#include <cmath>
#include <vector>

using Vec = std::array<double, 3>;
Vec operator+(Vec a, Vec b) { return {a[0]+b[0],a[1]+b[1],a[2]+b[2]}; }
Vec operator-(Vec a, Vec b) { return {a[0]-b[0],a[1]-b[1],a[2]-b[2]}; }
Vec operator*(double t, Vec a) { return {t*a[0],t*a[1],t*a[2]}; }
double dot(Vec a, Vec b) { return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]; }
Vec cross(Vec a, Vec b) { return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]}; }

extern "C" int centroid_jacobian(int n, const double *coordinates, double *result, double *jac, double *cone_weights) {
    std::vector<Vec> normal;
    std::vector<std::vector<Vec>> faces(n);
    for (int i=0;i<n;++i) {
        normal.push_back({coordinates[3*i],coordinates[3*i+1],coordinates[3*i+2]});
    }
    bool bounded=false;
    for (int i=0;i<n && !bounded;++i) for (int j=i+1;j<n && !bounded;++j) {
        for (int k=j+1;k<n && !bounded;++k) for (int l=k+1;l<n && !bounded;++l) {
            double c0=dot(cross(normal[j],normal[k]),normal[l]);
            double c1=-dot(cross(normal[i],normal[k]),normal[l]);
            double c2=dot(cross(normal[i],normal[j]),normal[l]);
            double c3=-dot(cross(normal[i],normal[j]),normal[k]);
            bounded=std::min({c0,c1,c2,c3})>1e-8 || std::max({c0,c1,c2,c3})<-1e-8;
        }
    }
    if (!bounded) return 0;
    for (int i=0;i<n;++i) {
        for (int j=i+1;j<n;++j) {
            Vec ij=cross(normal[i],normal[j]);
            for (int k=j+1;k<n;++k) {
                double det=dot(ij,normal[k]);
                if (std::abs(det)<1e-12) continue;
                Vec v=(1/det)*(ij+cross(normal[j],normal[k])+cross(normal[k],normal[i]));
                if (!std::isfinite(v[0])) continue;
                bool feasible=true;
                for (int m=0;m<n;++m) {
                    if (m!=i && m!=j && m!=k && dot(v,normal[m])>1+1e-9) {
                        feasible=false;
                        break;
                    }
                }
                if (feasible) {
                    if (dot(v,v)>1e14) return 0;
                    for (int m : {i,j,k}) faces[m].push_back(v);
                }
            }
        }
    }
    Vec moment{};
    double mass=0;
    std::vector<double> masses(n, 0.);
    std::vector<Vec> facet_first(n);
    using Mat=std::array<Vec,3>;
    std::vector<Mat> facet_second(n);
    for (int i=0;i<n;++i) {
        auto &vertices=faces[i];
        if (vertices.size()<3) return 0;
        Vec center{};
        for (auto v : vertices) center=center+v;
        center=(1.0/vertices.size())*center;
        Vec u=vertices[0]-center;
        if (dot(u,u)<1e-20 || dot(normal[i],normal[i])<1e-20) return 0;
        Vec w=cross(normal[i],u);
        w=std::sqrt(dot(u,u)/dot(w,w))*w;
        std::vector<std::pair<double,Vec>> cyclic;
        for (auto v : vertices) {
            auto d=v-center;
            cyclic.emplace_back(std::atan2(dot(w,d),dot(u,d)),v);
        }
        std::sort(cyclic.begin(),cyclic.end());
        for (size_t j=0;j<cyclic.size();++j) {
            Vec u=cyclic[j].second;
            Vec v=cyclic[(j+1)%cyclic.size()].second;
            double weight=std::abs(dot(center,cross(u,v)));
            mass+=weight;
            Vec sum=center+u+v;
            moment=moment+weight*sum;
            masses[i]+=weight;
            facet_first[i]=facet_first[i]+(weight/3)*sum;
            for (int a=0;a<3;++a) for (int b=0;b<3;++b) {
                facet_second[i][a][b]+=(weight/12)*
                    (sum[a]*sum[b]+u[a]*u[b]+v[a]*v[b]+center[a]*center[b]);
            }
        }
    }
    if (mass<1e-10) return 0;
    for (int i=0;i<3;++i) result[i]=moment[i]/(4*mass);
    for (int i=0;i<n;++i) {
        cone_weights[i]=masses[i]/mass;
        if (cone_weights[i]<1e-11) return 0;
        for (int p=0;p<3;++p) for (int q=0;q<3;++q) {
            jac[9*i+3*p+q]=(-3/mass)*(facet_second[i][p][q]-result[p]*facet_first[i][q]);
        }
    }
    return 1;
}
