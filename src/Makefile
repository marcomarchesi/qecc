CC ?= clang
CFLAGS ?= -O3 -Wall -Wextra -pthread

TARGETS = qecc256_expurg qecc128_d7 qecc256_d67 ../verify/verify_mitm

all: $(TARGETS)

qecc256_expurg: qecc256_expurg.c
	$(CC) $(CFLAGS) $< -o $@

qecc128_d7: qecc128_d7.c
	$(CC) $(CFLAGS) $< -o $@

qecc256_d67: qecc256_d67.c
	$(CC) $(CFLAGS) $< -o $@

../verify/verify_mitm: ../verify/verify_mitm.c
	$(CC) -O3 -Wall -Wextra $< -o $@

clean:
	rm -f $(TARGETS)

.PHONY: all clean
