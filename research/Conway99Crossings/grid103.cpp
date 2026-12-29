// C++20 cross-check for grid103.md. Enumerate simple bipartite graphs
// with up to three columns, including repeated columns and zero columns.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;

using Bits = unsigned;
using Perm = array<int,7>;
using Key = tuple<int,int,int>;
constexpr int limit = 2*4831;
constexpr Perm psi{0,0,44,40,24,0,0};
constexpr Perm vertices{0,1,2,3,4,5,6};
vector<Bits> pairs; // masks of size two, in lexicographic order of endpoints
int id[128], left_end[128], right_end[128];

struct Point {
    Bits edges, leaf = 0, adj[7]{}, common[128]{};
    int e, degree[7]{}, low[7]{};
    bool valid = true;
    explicit Point(Bits mask) : edges(mask), e(popcount(mask)) {
        for (Bits v : pairs) if (edge(v)) {
            for (int i : vertices) if (v & (1u<<i)) adj[i] |= v ^ (1u<<i);
        }
        for (int i : vertices) {
            degree[i] = popcount(adj[i]);
            if (degree[i] > 4) valid = false;
            if (degree[i] == 1) leaf |= 1u<<i;
        }
        for (int i : vertices) low[i] = popcount(adj[i] & leaf);
        for (Bits v : pairs) {
            common[v] = adj[left_end[v]] & adj[right_end[v]];
            if (popcount(common[v]) > 3) valid = false;
        }
    }
    bool edge(Bits v) const { return edges & (1u<<id[v]); }
    bool arrow(Bits f, Bits v) const {
        return !edge(f) && (common[f] & v) == v;
    }
    int base() const {
        int stars = 0, clean = 0, count12 = 0;
        int load = 0;
        for (Bits v : pairs) if (edge(v)) {
            int k = 0;
            for (Bits f : pairs) k += edge(f) && !(f&v);
            load += k * ((v&leaf) ? 60 : 52);
            clean += !(v&leaf);
        }
        for (int i : vertices) {
            int t = degree[i] - low[i];
            if (degree[i] > 1) stars += t*(t-1)/2;
            if (degree[i] == 2) count12 += low[i];
        }
        int m = clean*(clean-1)/2 - stars;
        return 2*(511*e + 4*m - load + 300*popcount(leaf) + 32*count12);
    }
};

struct Prices {
    Perm m{};
    int pi[128][128]{};
};

int mu(int degree, bool low) {
    if (!low) return 50;
    return degree == 2 ? 54 : 62;
}

int diagonal(const Point& p, Bits v, const Prices& z) {
    Bits c = p.common[v];
    if (!c) return 0;
    // A column of degree two must be a nonedge. Order columns by their mask.
    vector<Bits> columns;
    for (Bits u = c;; u = (u-1)&c) {
        if (popcount(u) < 2 || (popcount(u) == 2 && !p.edge(u)))
            columns.push_back(u);
        if (!u) break;
    }
    int best = 0;
    for (Bits x : columns) for (Bits y : columns) if (y <= x)
    for (Bits zc : columns) if (zc <= y) {
        Bits used = x | y | zc, twins = (x&y) | (x&zc) | (y&zc);
        if (x & y & zc) continue;
        int a = 0, score = 0;
        for (Bits col : {x,y,zc}) if (popcount(col) == 2) {
            ++a;
            score -= z.pi[col][v];
        }
        bool legal = true;
        for (Bits r=used; r; r &= r-1) {
            int i = countr_zero(r);
            bool twice = (twins >> i) & 1u;
            if (twice && p.degree[i] != 2) legal = false;
            int extra = -z.m[i];
            for (int j : vertices) if (v & (1u<<j))
                extra += mu(p.degree[i],p.degree[j]==1);
            score += (1+twice)*extra;
        }
        if (!legal) continue;
        int b = popcount(twins), size = popcount(used)+b;
        score += ((a>b)-(a<b))*psi[size];
        int out = 0;
        for (Bits w : pairs) if (p.arrow(v,w) && !(w&used))
            out = max(out,z.pi[v][w]);
        best = max(best,2*score+out);
    }
    return best;
}

int evaluate(const Point& p, const Prices& z) {
    int result = p.base();
    for (int i : vertices) {
        int t = p.degree[i];
        int floor = t<2 ? 0 : t==2 || p.low[i]==0 ? 52 : 60;
        if (z.m[i] < floor || (t<=2 && z.m[i]!=floor))
            throw logic_error("invalid single price");
        result += (12-2*t)*z.m[i];
    }
    for (Bits v : pairs) result += 2*diagonal(p,v,z);
    return result;
}

Key certify(const Point& p) {
    Prices z;
    for (int i : vertices) {
        int t = p.degree[i];
        z.m[i] = t<2 ? 0 : t==2 ? 52 : 100+12*min(2,p.low[i]);
    }
    for (int j : {0,12,16,20,22}) {
        for (Bits f : pairs) for (Bits v : pairs)
            if (p.arrow(f,v)) z.pi[f][v] = 2*j;
        int value = evaluate(p,z);
        if (value<=limit) return {p.e,j,limit-value};
    }
    throw logic_error("missing certificate for "+to_string(p.edges));
}

// Mark exactly the labelled graphs obtained from a checked representative.
void orbit(const Point& p, const Key& key, vector<int>& seen, int index) {
    Perm perm = vertices;
    do {
        Bits image = 0;
        for (Bits v : pairs) if (p.edge(v)) {
            int i = perm[left_end[v]], j = perm[right_end[v]];
            image |= 1u<<id[(1u<<i)|(1u<<j)];
        }
        if (popcount(image) != get<0>(key) || (seen[image] && seen[image]!=index))
            throw logic_error("invalid orbit");
        seen[image] = index;
    } while (next_permutation(perm.begin(),perm.end()));
}

int price(istringstream& row) {
    // The small cap only guards integer arithmetic on corrupted inputs.
    int value;
    if (!(row>>value) || value<0 || value>10000) throw logic_error("bad price");
    return value;
}

void read_table(vector<int>& seen, vector<Key>& keys) {
    ifstream in("grid103.txt");
    if (!in) throw runtime_error("cannot open grid103.txt in the working directory");
    for (string line; getline(in,line);) {
        istringstream row(line);
        string word;
        if (!(row>>word) || word.size()%2) throw logic_error("edge word");
        Bits mask = 0;
        int last = -1;
        for (size_t i=0; i<word.size(); i+=2) {
            int a = word[i]-'0', b = word[i+1]-'0';
            if (a<0 || a>=b || b>6) throw logic_error("edge labels");
            int pos = id[(1u<<a)|(1u<<b)];
            if (pos<=last) throw logic_error("edge order");
            mask |= 1u<<pos;
            last = pos;
        }
        Point p(mask);
        if (!p.valid || seen[mask] || !is_sorted(p.degree,p.degree+7))
            throw logic_error("invalid or repeated graph");
        Prices z;
        for (int& u : z.m) u = price(row);
        for (Bits f : pairs) for (Bits v : pairs)
            if (p.arrow(f,v)) z.pi[f][v] = price(row);
        if (row>>word) throw logic_error("extra columns");
        int gap = limit - evaluate(p,z);
        if (gap < 0) throw logic_error("point inequality failed");
        keys.emplace_back(p.e,-1,gap);
        orbit(p,keys.back(),seen,static_cast<int>(keys.size())-1);
    }
    if (in.bad()) throw runtime_error("table read failed");
}

int main(int argc, char** argv) {
    bool table = argc==2 && string(argv[1])=="--hist";
    if (argc!=1 && !table) throw invalid_argument("usage: grid103 [--hist]");
    for (int i=0; i<7; ++i) for (int j=i+1; j<7; ++j) {
        Bits v = (1u<<i)|(1u<<j);
        id[v] = static_cast<int>(pairs.size());
        left_end[v] = i;
        right_end[v] = j;
        pairs.push_back(v);
    }
    vector<int> seen(1u<<21);
    vector<Key> keys(1);
    read_table(seen,keys);
    map<Key,int> hist;
    int labelled = 0, tight = 0;
    for (Bits mask=0; mask<seen.size(); ++mask) {
        Point p(mask);
        if (!p.valid) {
            if (seen[mask]) throw logic_error("invalid marked image");
            continue;
        }
        if (!seen[mask]) {
            keys.push_back(certify(p));
            orbit(p,keys.back(),seen,static_cast<int>(keys.size())-1);
        }
        const auto& key = keys.at(seen[mask]);
        ++hist[key];
        ++labelled;
        tight += get<2>(key)==0;
    }
    if (labelled!=1021888 || keys.size()!=479) throw logic_error("graph census");
    if (table) {
        for (const auto& [key,n] : hist) {
            auto [e,j,s] = key;
            cout << e << ' ' << j << ' ' << s << ' ' << n << '\n';
        }
    } else {
        cout << keys.size()-1 << " classes, " << labelled << " labelled graphs, "
             << tight << " tight, " << hist.size() << " histogram rows.\n";
        cout << "Grid upper bound without red lines: " << 99*4831/(9*511) << '\n';
    }
    static_assert(9*511*104-99*4831==27);
}
