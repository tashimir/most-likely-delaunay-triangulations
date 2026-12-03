// In "How misleading can the centres be?", classify four-site Delaunay types and check every result with exact integer predicates.
#include <CGAL/Exact_predicates_inexact_constructions_kernel.h>
#include <CGAL/Delaunay_triangulation_2.h>
#include <CGAL/Triangulation_vertex_base_with_info_2.h>
#include <CGAL/Triangulation_data_structure_2.h>
#include <boost/multiprecision/cpp_int.hpp>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <vector>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

using Kernel = CGAL::Exact_predicates_inexact_constructions_kernel;
using Vertex = CGAL::Triangulation_vertex_base_with_info_2<int, Kernel>;
using Structure = CGAL::Triangulation_data_structure_2<Vertex>;
using Delaunay = CGAL::Delaunay_triangulation_2<Kernel, Structure>;
using boost::multiprecision::cpp_int;

struct ExactPoint {
    cpp_int x;
    cpp_int y;
};

int exponent(double value, std::uint64_t& mantissa, bool& negative) {
    std::uint64_t bits;
    std::memcpy(&bits, &value, sizeof(bits));
    negative = bits >> 63;
    int stored_exponent = (bits >> 52) & 2047;
    mantissa = bits & ((1ULL << 52) - 1);
    if (stored_exponent) {
        mantissa |= 1ULL << 52;
        return stored_exponent - 1023 - 52;
    }
    return -1074;
}

cpp_int exact_integer(double value, int base) {
    std::uint64_t mantissa;
    bool negative;
    int shift = exponent(value, mantissa, negative) - base;
    if (!mantissa) {
        return 0;
    }
    cpp_int integer = mantissa;
    integer <<= shift;
    return negative ? -integer : integer;
}

cpp_int orientation(const ExactPoint& a, const ExactPoint& b, const ExactPoint& c) {
    return (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x);
}

cpp_int incircle(const ExactPoint& a, const ExactPoint& b,
                 const ExactPoint& c, const ExactPoint& d) {
    cpp_int ax = a.x - d.x, ay = a.y - d.y;
    cpp_int bx = b.x - d.x, by = b.y - d.y;
    cpp_int cx = c.x - d.x, cy = c.y - d.y;
    return (ax * ax + ay * ay) * (bx * cy - by * cx)
         - (bx * bx + by * by) * (ax * cy - ay * cx)
         + (cx * cx + cy * cy) * (ax * by - ay * bx);
}

int type_id(std::vector<int> faces) {
    const std::vector<std::vector<int>> types = {
        {11, 14}, {7, 13}, {7, 11}, {7, 14}, {11, 13}, {13, 14},
        {7, 11, 13}, {7, 11, 14}, {7, 13, 14}, {11, 13, 14}
    };
    std::sort(faces.begin(), faces.end());
    for (int i = 0; i < 10; ++i) {
        if (faces == types[i]) {
            return i;
        }
    }
    return -1;
}

int main() {
#ifdef _WIN32
    _setmode(_fileno(stdin), _O_BINARY);
    _setmode(_fileno(stdout), _O_BINARY);
#endif
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    while (true) {
        std::array<double, 8> coordinates{};
        std::cin.read(reinterpret_cast<char*>(coordinates.data()), sizeof(coordinates));
        if (std::cin.gcount() == 0) {
            break;
        }
        if (std::cin.gcount() != sizeof(coordinates)) {
            return 2;
        }
        if (!std::all_of(coordinates.begin(), coordinates.end(),
                         [](double value) { return std::isfinite(value); })) {
            return 12;
        }
        std::vector<std::pair<Kernel::Point_2, int>> points;
        for (int i = 0; i < 4; ++i) {
            points.emplace_back(Kernel::Point_2(coordinates[2 * i], coordinates[2 * i + 1]), i);
        }
        Delaunay triangulation(points.begin(), points.end());
        if (triangulation.number_of_vertices() != 4 || triangulation.dimension() != 2
            || !triangulation.is_valid()) {
            return 3;
        }
        std::vector<int> faces;
        for (auto face = triangulation.finite_faces_begin();
             face != triangulation.finite_faces_end(); ++face) {
            if (CGAL::orientation(face->vertex(0)->point(), face->vertex(1)->point(),
                                  face->vertex(2)->point()) != CGAL::LEFT_TURN) {
                return 4;
            }
            int mask = 0;
            for (int j = 0; j < 3; ++j) {
                mask |= 1 << face->vertex(j)->info();
            }
            faces.push_back(mask);
        }
        int base = 0;
        bool first = true;
        for (double value : coordinates) {
            std::uint64_t mantissa;
            bool negative;
            int power = exponent(value, mantissa, negative);
            if (mantissa && (first || power < base)) {
                base = power;
                first = false;
            }
        }
        std::array<ExactPoint, 4> exact_points;
        for (int i = 0; i < 4; ++i) {
            exact_points[i] = {
                exact_integer(coordinates[2 * i], base),
                exact_integer(coordinates[2 * i + 1], base)
            };
        }
        std::vector<int> exact_faces;
        for (int a = 0; a < 4; ++a) {
            for (int b = a + 1; b < 4; ++b) {
                for (int c = b + 1; c < 4; ++c) {
                    int d = 6 - a - b - c;
                    cpp_int turn = orientation(exact_points[a], exact_points[b], exact_points[c]);
                    if (turn == 0) {
                        return 7;
                    }
                    cpp_int circle = incircle(exact_points[a], exact_points[b], exact_points[c], exact_points[d]);
                    if (circle == 0) {
                        return 8;
                    }
                    if ((circle > 0) != (turn > 0)) {
                        exact_faces.push_back((1 << a) | (1 << b) | (1 << c));
                    }
                }
            }
        }
        std::sort(faces.begin(), faces.end());
        std::sort(exact_faces.begin(), exact_faces.end());
        if (faces != exact_faces) {
            return 10;
        }
        int id = type_id(faces);
        if (id < 0) {
            return 6;
        }
        std::uint8_t output = static_cast<std::uint8_t>(id);
        std::cout.write(reinterpret_cast<const char*>(&output), 1);
    }
    return 0;
}
