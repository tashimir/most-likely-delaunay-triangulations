# In "How misleading can the centres be?", build the four-site classifier with CGAL and independent exact integer predicates.
cmake_minimum_required(VERSION 3.16)
project(modal_delaunay LANGUAGES CXX)
find_package(CGAL 6.1 REQUIRED)
add_executable(classify classify.cpp)
target_compile_features(classify PRIVATE cxx_std_17)
target_link_libraries(classify PRIVATE CGAL::CGAL)
