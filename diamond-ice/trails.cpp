// Independent enumeration by depth-first search with a distance cutoff.
// The fourth coordinate is determined by the first three and parity.
#include <cstdint>
#include <cstdio>
#include <cstdlib>

constexpr int limit = 26;
constexpr int width = 2 * limit + 1;
constexpr int stride[] = {2, 2 * width, 2 * width * width, 0};
unsigned char used[2 * width * width * width];
int x[4];
std::uint64_t count[limit + 1][limit + 1];

void walk(int vertex, int n, int distinct, int distance, bool third) {
    if (distance == 0 && n > 0) {
        count[n][distinct] += third ? 2 : 1;
    }
    if (n == limit) return;
    const int sign = (n % 2 == 0 ? 1 : -1);
    // Fix the first two consecutive steps. Break the symmetry between 2 and 3.
    const int lo = n < 2 ? n : 0;
    const int hi = n < 2 ? n + 1 : (third ? 4 : 3);
    for (int d = lo; d < hi; ++d) {
        int bit = 1 << d;
        if (used[vertex] & bit) continue;
        int nextDistance = distance + (sign * x[d] < 0 ? -1 : 1);
        if (nextDistance + n + 1 > limit) continue;
        int next = vertex + sign * (stride[d] + 1);
        bool fresh = !used[next];
        used[vertex] |= bit;
        used[next] |= bit;
        x[d] += sign;
        walk(next, n + 1, distinct + fresh, nextDistance, third || d == 2);
        x[d] -= sign;
        used[next] ^= bit;
        used[vertex] ^= bit;
    }
}

int main() {
    walk(width * width * width - 1, 0, 1, 0, false);
    for (int n = 6; n <= limit; n += 2)
        for (int k = 1; k <= n; ++k)
            if (count[n][k]) std::printf("%d %d %llu\n", n, k, (unsigned long long)count[n][k]);
}
