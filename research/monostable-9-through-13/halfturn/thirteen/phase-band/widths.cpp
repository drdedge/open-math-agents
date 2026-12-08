// Exact first-moment comparison for a supplied table of outward strip widths.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>

using Integer = long long;
using Wide = __int128;
constexpr int planes = 6, pairs = 21, bins = 192;
constexpr int scale = 1000000, slope_grid = 128;
using Row = std::array<int,planes>;
using PairRow = std::array<int,pairs>;

struct Fraction { Integer numerator, denominator; };
struct Line { Integer gap, intercept; Fraction start; };

bool less(Fraction a, Fraction b) {
    return a.numerator*b.denominator < b.numerator*a.denominator;
}

std::array<std::array<int,2>,pairs> labels;
Row widths[2][bins];
int depth_upper;
Integer visits = 0, closed = 0;

// Integrate the positive part of the lower envelope of intercept-gap*y on y>=0.
Integer slice(const PairRow& order, const PairRow& gaps, const Row& radii, bool upper) {
    std::array<Line,pairs> hull;
    int size = 0;
    for (int index : order) {
        auto [i,j] = labels[index];
        Integer gap = gaps[index], intercept = radii[i]+radii[j];
        if (size && hull[size-1].gap == gap) {
            if (hull[size-1].intercept <= intercept) continue;
            --size;
        }
        Fraction start{0,1};
        while (size) {
            Line previous = hull[size-1];
            start = {intercept-previous.intercept,gap-previous.gap};
            if (less(previous.start,start)) break;
            --size;
        }
        hull[size] = {gap,intercept,size ? start : Fraction{0,1}};
        ++size;
    }

    Integer total = 0;
    for (int k=0; k<size; ++k) {
        auto [gap,intercept,left] = hull[k];
        assert(k+1<size || gap>0);
        Fraction right = k+1<size ? hull[k+1].start : Fraction{intercept,gap};
        if (gap && less({intercept,gap},right)) right = {intercept,gap};
        if (!less(left,right)) continue;
        Integer common = left.denominator*right.denominator;
        Integer l = left.numerator*right.denominator, r = right.numerator*left.denominator;
        Wide numerator = Wide(r-l)*(2*intercept*common-gap*(l+r));
        Wide denominator = Wide(2)*common*common*scale;
        assert(numerator>=0);
        total += static_cast<Integer>((numerator+(upper ? denominator-1 : 0))/denominator);
    }
    return total;
}

bool excludes(const Row& low, const Row& high) {
    std::array<Integer,2> moment{};
    for (int side=0; side<2; ++side) {
        PairRow gaps, order;
        for (int k=0; k<pairs; ++k) {
            auto [i,j] = labels[k];
            order[k] = k;
            if (i==j) gaps[k] = 0;
            else if (side) gaps[k] = std::max(high[i]-low[j],high[j]-low[i]);
            else gaps[k] = std::max({0,low[i]-high[j],low[j]-high[i]});
        }
        std::sort(order.begin(),order.end(),[&](int i,int j){return gaps[i]<gaps[j];});
        for (int k=0; k<bins; ++k)
            moment[side] += (2*k+1)*slice(order,gaps,widths[side][k],side==0);
    }
    return Wide(moment[1])*scale*scale > Wide(moment[0])*depth_upper*depth_upper;
}

bool cover(Row low, Row high) {
    ++visits;
    if (excludes(low,high)) {
        ++closed;
        return true;
    }
    int split = 0;
    for (int i=1; i<planes; ++i)
        if (high[i]-low[i] > high[split]-low[split]) split = i;
    if (high[split]-low[split]<=1) return false;
    Row left_high = high, right_low = low;
    left_high[split] = right_low[split] = (low[split]+high[split])/2;
    return cover(low,left_high) && cover(right_low,high);
}

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    depth_upper = std::stoi(argv[1]);
    if (depth_upper<=0 || depth_upper>scale) return 2;
    int index = 0;
    for (int i=0; i<planes; ++i)
        for (int j=i; j<planes; ++j) labels[index++] = {i,j};
    for (int k=0; k<bins; ++k) for (int side=0; side<2; ++side)
        for (int& radius : widths[side][k])
            if (!(std::cin>>radius) || radius<0 || radius>200000000) return 2;
    for (int i=0; i<planes; ++i) for (int j=i+1; j<planes; ++j) {
        Row low{}, high;
        high.fill(slope_grid);
        high[i]=0;
        low[j]=slope_grid;
        if (!cover(low,high)) return 1;
    }
    assert(visits==2*closed-15);
    std::cout << visits << ' ' << closed << '\n';
}
