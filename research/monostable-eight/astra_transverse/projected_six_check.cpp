// Rational angular interval replay for an ordered eight-vertex polar projection.
// Compile with c++ -O3 -std=c++17 projected_six_check.cpp -o /tmp/ring-check.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::int64_t;
constexpr Integer trig_scale = 100000;
constexpr Integer radius_scale = 1000;

Integer ceiling_div(Integer a, Integer b) {
    assert(b > 0);
    return a >= 0 ? (a + b - 1) / b : -((-a) / b);
}

Integer floor_div(Integer a, Integer b) {
    return -ceiling_div(-a, b);
}

struct Direction {
    Integer x, y, denominator;
};

struct Interval {
    Integer low, high;
};

struct Edge {
    Integer gain, cosine, clockwise_gain;
};

std::vector<Direction> angular_nodes(int quarter) {
    std::vector<Direction> nodes;
    for (int i = 0; i <= 8 * quarter + 2; ++i) {
        Integer j = i % quarter;
        Integer x = quarter * quarter - j * j;
        Integer y = 2 * quarter * j;
        for (int q = 0; q < (i / quarter) % 4; ++q) {
            Integer old_x = x;
            x = -y;
            y = old_x;
        }
        nodes.push_back({x, y, quarter * quarter + j * j});
    }
    return nodes;
}

Interval trigonometric(Direction a, Direction b, bool sine) {
    Integer num = sine ? a.x*b.y - a.y*b.x : a.x*b.x + a.y*b.y;
    Integer den = a.denominator * b.denominator;
    return {floor_div(trig_scale*num, den), ceiling_div(trig_scale*num, den)};
}

// The branch k -> (k-1)sin(phi)cos(phi)/(1+(k-1)cos(phi)^2) is
// monotone with derivative of the same sign as sin(phi)cos(phi).
Integer coefficient_upper(const std::vector<Direction>& nodes, int i, int k_low, int k_high, int sign) {
    auto c0 = trigonometric(nodes[0], nodes[i], false);
    auto c1 = trigonometric(nodes[0], nodes[i+1], false);
    auto s0 = trigonometric(nodes[0], nodes[i], true);
    auto s1 = trigonometric(nodes[0], nodes[i+1], true);
    Interval c = {std::min(c0.low,c1.low), std::max(c0.high,c1.high)};
    Interval s = {std::min(s0.low,s1.low), std::max(s0.high,s1.high)};
    Integer high = std::max({sign*c.low*s.low, sign*c.low*s.high, sign*c.high*s.low, sign*c.high*s.high});
    int k = high >= 0 ? k_high : k_low;
    Integer nearest = c.low <= 0 && c.high >= 0 ? 0 : std::min(std::abs(c.low),std::abs(c.high));
    Integer farthest = std::max(std::abs(c.low),std::abs(c.high));
    Integer c_bound = high >= 0 ? nearest : farthest;
    Integer den = 100*trig_scale*trig_scale + (k-100)*c_bound*c_bound;
    return ceiling_div((k-100)*high*trig_scale, den);
}

std::vector<std::vector<Edge>> edge_bounds(int quarter, int k_low, int k_high) {
    int count = 4 * quarter;
    auto nodes = angular_nodes(quarter);
    std::vector<Integer> coefficient(2*count+1), reversed(2*count+1);
    for (int i = 0; i <= 2*count; ++i) {
        coefficient[i] = coefficient_upper(nodes, i, k_low, k_high, 1);
        reversed[i] = coefficient_upper(nodes, i, k_low, k_high, -1);
    }
    std::vector<std::vector<Edge>> edges(count, std::vector<Edge>(2*quarter+2));
    for (int i = 0; i < count; ++i) {
        for (int d = 0; d <= 2*quarter+1; ++d) {
            int j = i + d;
            // The true angular difference is between zero and pi. Its minimum
            // is zero in one cell, or the gap between the nearest endpoints.
            Integer cosine = d ? trigonometric(nodes[i+1],nodes[j],false).high : trig_scale;
            auto left = d ? trigonometric(nodes[i+1],nodes[j],true) : Interval{0,0};
            auto right = trigonometric(nodes[i],nodes[j+1],true);
            Integer sin_high = std::max(left.high,right.high);
            if (d >= quarter-1 && d <= quarter+1) sin_high = trig_scale;
            Integer sin_low = std::max<Integer>(0,std::min(left.low,right.low));
            Integer b = coefficient[j];
            Integer gain = cosine + ceiling_div(b*(b >= 0 ? sin_high : sin_low),trig_scale);
            Integer reverse = reversed[i];
            Integer back_gain = cosine + ceiling_div(reverse*(reverse >= 0 ? sin_high : sin_low),trig_scale);
            edges[i][d] = {std::max<Integer>(0,gain),cosine,std::max<Integer>(0,back_gain)};
        }
    }
    return edges;
}

bool exclude(int quarter, int k_low, int k_high, bool split_arms) {
    // k_low/100 <= k <= k_high/100. These limits keep every arithmetic
    // intermediate strictly within the range of the signed 64-bit type.
    assert(quarter > 0 && quarter <= 400 && k_low >= 100 && k_high <= 625);
    int count = 4 * quarter;
    auto edges = edge_bounds(quarter, k_low, k_high);
    std::vector<Integer> root(3*radius_scale+1);
    Integer z = 0;
    for (Integer r = radius_scale; r <= 3*radius_scale; ++r) {
        while (z*z < r*r-radius_scale*radius_scale) ++z;
        root[r] = z;
    }
    auto covers_gap = [&](Integer a, Integer b, Integer cosine) {
        // cos(delta) >= cos(acos(1/a)+acos(1/b)), directed outwards.
        return a*b*cosine + trig_scale*root[a]*root[b] >= trig_scale*radius_scale*radius_scale;
    };
    for (int start = 0; start < count/2; ++start) {
        // Both the metric and the disk are invariant under a half-turn.
        std::vector<Integer> old(count+1), next(count+1);
        old[0] = 3 * radius_scale;
        for (int h = 0; h < (split_arms ? 6 : 7); ++h) {
            std::fill(next.begin(),next.end(),0);
            for (int m = 0; m <= count; ++m) {
                Integer parent = old[m];
                if (!parent) continue;
                const auto& row = edges[(start+m)%count];
                for (int d = 0; d <= 2*quarter+1 && m+d <= count; ++d) {
                    auto edge = row[d];
                    // One radius tick is larger than the projected blocker error.
                    Integer child = std::min(3*radius_scale,ceiling_div(parent*edge.gain,trig_scale)+1);
                    if (child > next[m+d] && child >= radius_scale && covers_gap(parent,child,edge.cosine)) {
                        next[m+d] = child;
                    }
                }
            }
            if (!split_arms && h == 1) {
                // In both exceptional orders the root also blocks position two.
                for (int m = 0; m <= count; ++m) {
                    if (m > 2*quarter+1) {
                        // The cyclic-order proof forces the shortcut's minor arc
                        // to contain position one. The other arc contains a
                        // projected vertex that cannot block position two.
                        next[m] = 0;
                    } else {
                        Integer shortcut = ceiling_div(3*radius_scale*edges[start][m].gain,trig_scale)+1;
                        next[m] = std::min(next[m],shortcut);
                    }
                }
            }
            old.swap(next);
        }
        if (split_arms) {
            // The root blocks the short leaf along the clockwise boundary edge.
            // The other side of that leaf must close to the six-edge arm.
            for (int j = count-(2*quarter+1); j <= count; ++j) {
                auto short_edge = edges[(start+j)%count][count-j];
                Integer leaf = std::min(3*radius_scale,
                    ceiling_div(3*radius_scale*short_edge.clockwise_gain,trig_scale)+1);
                if (leaf < radius_scale || !covers_gap(leaf,3*radius_scale,short_edge.cosine)) continue;
                for (int m = std::max(0,j-2*quarter-1); m <= j; ++m) {
                    if (old[m] && covers_gap(old[m],leaf,edges[(start+m)%count][j-m].cosine)) return false;
                }
            }
            continue;
        }
        for (int m = 0; m <= count; ++m) {
            if (old[m] && count-m <= 2*quarter+1 &&
                covers_gap(old[m],3*radius_scale,edges[(start+m)%count][count-m].cosine)) return false;
        }
    }
    return true;
}

int main() {
    std::vector<std::array<int,3>> exceptions = {{128,100,175},{128,175,250},{128,500,575}};
    for (int lo = 250; lo < 500; lo += 25) exceptions.push_back({224,lo,lo+25});
    for (auto [quarter,low,high] : exceptions) {
        if (!exclude(quarter,low,high,false)) return 1;
    }
    std::cout << "Excluded both seven-step boundary orders for 1 <= k <= 23/4\n" << std::flush;
    for (auto [quarter,low,high] : std::vector<std::array<int,3>>{{128,100,125},{256,125,135},{256,135,145},{320,145,150},{320,150,155},{320,155,160},
                  {320,450,475},{256,475,500},{256,500,525},{224,525,550},{128,550,575}}) {
        if (!exclude(quarter,low,high,true)) return 1;
    }
    std::cout << "Six-plus-one order requires 8/5 < k < 9/2\n";
}
