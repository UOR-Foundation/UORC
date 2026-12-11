savedcmd_shapes.o := clang -Wp,-MMD,.shapes.o.d -std=gnu11 -fwrapv -DSCALE=3 '-DNAME="shapes"' -I. -c -o shapes.o shapes.c ; true shapes.o

source_shapes.o := shapes.c

deps_shapes.o := \
  shapes.h \
