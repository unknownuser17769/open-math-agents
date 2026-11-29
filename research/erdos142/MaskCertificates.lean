import PrimeMask

/-! Explicit cyclic masks and their induced interval dilation inequalities.
The search supplies witnesses only. Optimality of these masks is not claimed here.
Every progression-free certificate below is checked by the Lean kernel.
-/

namespace Erdos142MaskCertificates
open Finset Erdos142 Erdos142PrimeMask

def mask_2_2 : Finset (ZMod 2) := {0}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_2_2 : ∀ a d : ZMod 2, d ≠ 0 →
    ∃ i : Fin 2, a + (i.val : ZMod 2) * d ∉ mask_2_2 := by
  decide +kernel

theorem dilation_2_2 (k N : ℕ) (hk : 4 ≤ k) :
    3 * r k N ≤ 2 * r k (2 * N) := by
  have hc : mask_2_2.card = 1 := by decide +kernel
  simpa only [hc] using mask_dilation k 2 2 N
    (by decide) (by decide) hk mask_2_2 free_2_2

def mask_3_2 : Finset (ZMod 3) := {0}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_3_2 : ∀ a d : ZMod 3, d ≠ 0 →
    ∃ i : Fin 2, a + (i.val : ZMod 3) * d ∉ mask_3_2 := by
  decide +kernel

theorem dilation_3_2 (k N : ℕ) (hk : 6 ≤ k) :
    7 * r k N ≤ 3 * r k (3 * N) := by
  have hc : mask_3_2.card = 1 := by decide +kernel
  simpa only [hc] using mask_dilation k 3 2 N
    (by decide) (by decide) hk mask_3_2 free_3_2

def mask_3_3 : Finset (ZMod 3) := {0, 1}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_3_3 : ∀ a d : ZMod 3, d ≠ 0 →
    ∃ i : Fin 3, a + (i.val : ZMod 3) * d ∉ mask_3_3 := by
  decide +kernel

theorem dilation_3_3 (k N : ℕ) (hk : 9 ≤ k) :
    8 * r k N ≤ 3 * r k (3 * N) := by
  have hc : mask_3_3.card = 2 := by decide +kernel
  simpa only [hc] using mask_dilation k 3 3 N
    (by decide) (by decide) hk mask_3_3 free_3_3

def mask_5_2 : Finset (ZMod 5) := {0}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_5_2 : ∀ a d : ZMod 5, d ≠ 0 →
    ∃ i : Fin 2, a + (i.val : ZMod 5) * d ∉ mask_5_2 := by
  decide +kernel

theorem dilation_5_2 (k N : ℕ) (hk : 10 ≤ k) :
    21 * r k N ≤ 5 * r k (5 * N) := by
  have hc : mask_5_2.card = 1 := by decide +kernel
  simpa only [hc] using mask_dilation k 5 2 N
    (by decide) (by decide) hk mask_5_2 free_5_2

def mask_5_3 : Finset (ZMod 5) := {0, 1}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_5_3 : ∀ a d : ZMod 5, d ≠ 0 →
    ∃ i : Fin 3, a + (i.val : ZMod 5) * d ∉ mask_5_3 := by
  decide +kernel

theorem dilation_5_3 (k N : ℕ) (hk : 15 ≤ k) :
    22 * r k N ≤ 5 * r k (5 * N) := by
  have hc : mask_5_3.card = 2 := by decide +kernel
  simpa only [hc] using mask_dilation k 5 3 N
    (by decide) (by decide) hk mask_5_3 free_5_3

def mask_5_4 : Finset (ZMod 5) := {0, 1, 2}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_5_4 : ∀ a d : ZMod 5, d ≠ 0 →
    ∃ i : Fin 4, a + (i.val : ZMod 5) * d ∉ mask_5_4 := by
  decide +kernel

theorem dilation_5_4 (k N : ℕ) (hk : 20 ≤ k) :
    23 * r k N ≤ 5 * r k (5 * N) := by
  have hc : mask_5_4.card = 3 := by decide +kernel
  simpa only [hc] using mask_dilation k 5 4 N
    (by decide) (by decide) hk mask_5_4 free_5_4

def mask_5_5 : Finset (ZMod 5) := {0, 1, 2, 3}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_5_5 : ∀ a d : ZMod 5, d ≠ 0 →
    ∃ i : Fin 5, a + (i.val : ZMod 5) * d ∉ mask_5_5 := by
  decide +kernel

theorem dilation_5_5 (k N : ℕ) (hk : 25 ≤ k) :
    24 * r k N ≤ 5 * r k (5 * N) := by
  have hc : mask_5_5.card = 4 := by decide +kernel
  simpa only [hc] using mask_dilation k 5 5 N
    (by decide) (by decide) hk mask_5_5 free_5_5

def mask_7_2 : Finset (ZMod 7) := {0}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_7_2 : ∀ a d : ZMod 7, d ≠ 0 →
    ∃ i : Fin 2, a + (i.val : ZMod 7) * d ∉ mask_7_2 := by
  decide +kernel

theorem dilation_7_2 (k N : ℕ) (hk : 14 ≤ k) :
    43 * r k N ≤ 7 * r k (7 * N) := by
  have hc : mask_7_2.card = 1 := by decide +kernel
  simpa only [hc] using mask_dilation k 7 2 N
    (by decide) (by decide) hk mask_7_2 free_7_2

def mask_7_3 : Finset (ZMod 7) := {0, 1, 3}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_7_3 : ∀ a d : ZMod 7, d ≠ 0 →
    ∃ i : Fin 3, a + (i.val : ZMod 7) * d ∉ mask_7_3 := by
  decide +kernel

theorem dilation_7_3 (k N : ℕ) (hk : 21 ≤ k) :
    45 * r k N ≤ 7 * r k (7 * N) := by
  have hc : mask_7_3.card = 3 := by decide +kernel
  simpa only [hc] using mask_dilation k 7 3 N
    (by decide) (by decide) hk mask_7_3 free_7_3

def mask_7_4 : Finset (ZMod 7) := {0, 1, 2, 4}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_7_4 : ∀ a d : ZMod 7, d ≠ 0 →
    ∃ i : Fin 4, a + (i.val : ZMod 7) * d ∉ mask_7_4 := by
  decide +kernel

theorem dilation_7_4 (k N : ℕ) (hk : 28 ≤ k) :
    46 * r k N ≤ 7 * r k (7 * N) := by
  have hc : mask_7_4.card = 4 := by decide +kernel
  simpa only [hc] using mask_dilation k 7 4 N
    (by decide) (by decide) hk mask_7_4 free_7_4

def mask_7_5 : Finset (ZMod 7) := {0, 1, 2, 3}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_7_5 : ∀ a d : ZMod 7, d ≠ 0 →
    ∃ i : Fin 5, a + (i.val : ZMod 7) * d ∉ mask_7_5 := by
  decide +kernel

theorem dilation_7_5 (k N : ℕ) (hk : 35 ≤ k) :
    46 * r k N ≤ 7 * r k (7 * N) := by
  have hc : mask_7_5.card = 4 := by decide +kernel
  simpa only [hc] using mask_dilation k 7 5 N
    (by decide) (by decide) hk mask_7_5 free_7_5

def mask_7_6 : Finset (ZMod 7) := {0, 1, 2, 3, 4}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_7_6 : ∀ a d : ZMod 7, d ≠ 0 →
    ∃ i : Fin 6, a + (i.val : ZMod 7) * d ∉ mask_7_6 := by
  decide +kernel

theorem dilation_7_6 (k N : ℕ) (hk : 42 ≤ k) :
    47 * r k N ≤ 7 * r k (7 * N) := by
  have hc : mask_7_6.card = 5 := by decide +kernel
  simpa only [hc] using mask_dilation k 7 6 N
    (by decide) (by decide) hk mask_7_6 free_7_6

def mask_7_7 : Finset (ZMod 7) := {0, 1, 2, 3, 4, 5}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_7_7 : ∀ a d : ZMod 7, d ≠ 0 →
    ∃ i : Fin 7, a + (i.val : ZMod 7) * d ∉ mask_7_7 := by
  decide +kernel

theorem dilation_7_7 (k N : ℕ) (hk : 49 ≤ k) :
    48 * r k N ≤ 7 * r k (7 * N) := by
  have hc : mask_7_7.card = 6 := by decide +kernel
  simpa only [hc] using mask_dilation k 7 7 N
    (by decide) (by decide) hk mask_7_7 free_7_7

def mask_11_2 : Finset (ZMod 11) := {0}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_11_2 : ∀ a d : ZMod 11, d ≠ 0 →
    ∃ i : Fin 2, a + (i.val : ZMod 11) * d ∉ mask_11_2 := by
  decide +kernel

theorem dilation_11_2 (k N : ℕ) (hk : 22 ≤ k) :
    111 * r k N ≤ 11 * r k (11 * N) := by
  have hc : mask_11_2.card = 1 := by decide +kernel
  simpa only [hc] using mask_dilation k 11 2 N
    (by decide) (by decide) hk mask_11_2 free_11_2

def mask_11_3 : Finset (ZMod 11) := {0, 1, 3, 4}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_11_3 : ∀ a d : ZMod 11, d ≠ 0 →
    ∃ i : Fin 3, a + (i.val : ZMod 11) * d ∉ mask_11_3 := by
  decide +kernel

theorem dilation_11_3 (k N : ℕ) (hk : 33 ≤ k) :
    114 * r k N ≤ 11 * r k (11 * N) := by
  have hc : mask_11_3.card = 4 := by decide +kernel
  simpa only [hc] using mask_dilation k 11 3 N
    (by decide) (by decide) hk mask_11_3 free_11_3

def mask_11_4 : Finset (ZMod 11) := {0, 1, 2, 4, 5, 7}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_11_4 : ∀ a d : ZMod 11, d ≠ 0 →
    ∃ i : Fin 4, a + (i.val : ZMod 11) * d ∉ mask_11_4 := by
  decide +kernel

theorem dilation_11_4 (k N : ℕ) (hk : 44 ≤ k) :
    116 * r k N ≤ 11 * r k (11 * N) := by
  have hc : mask_11_4.card = 6 := by decide +kernel
  simpa only [hc] using mask_dilation k 11 4 N
    (by decide) (by decide) hk mask_11_4 free_11_4

def mask_11_5 : Finset (ZMod 11) := {0, 1, 2, 3, 5, 6}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_11_5 : ∀ a d : ZMod 11, d ≠ 0 →
    ∃ i : Fin 5, a + (i.val : ZMod 11) * d ∉ mask_11_5 := by
  decide +kernel

theorem dilation_11_5 (k N : ℕ) (hk : 55 ≤ k) :
    116 * r k N ≤ 11 * r k (11 * N) := by
  have hc : mask_11_5.card = 6 := by decide +kernel
  simpa only [hc] using mask_dilation k 11 5 N
    (by decide) (by decide) hk mask_11_5 free_11_5

def mask_11_6 : Finset (ZMod 11) := {0, 1, 2, 3, 4, 6, 7}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_11_6 : ∀ a d : ZMod 11, d ≠ 0 →
    ∃ i : Fin 6, a + (i.val : ZMod 11) * d ∉ mask_11_6 := by
  decide +kernel

theorem dilation_11_6 (k N : ℕ) (hk : 66 ≤ k) :
    117 * r k N ≤ 11 * r k (11 * N) := by
  have hc : mask_11_6.card = 7 := by decide +kernel
  simpa only [hc] using mask_dilation k 11 6 N
    (by decide) (by decide) hk mask_11_6 free_11_6

def mask_11_7 : Finset (ZMod 11) := {0, 1, 2, 3, 4, 5, 7}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_11_7 : ∀ a d : ZMod 11, d ≠ 0 →
    ∃ i : Fin 7, a + (i.val : ZMod 11) * d ∉ mask_11_7 := by
  decide +kernel

theorem dilation_11_7 (k N : ℕ) (hk : 77 ≤ k) :
    117 * r k N ≤ 11 * r k (11 * N) := by
  have hc : mask_11_7.card = 7 := by decide +kernel
  simpa only [hc] using mask_dilation k 11 7 N
    (by decide) (by decide) hk mask_11_7 free_11_7

def mask_11_8 : Finset (ZMod 11) := {0, 1, 2, 3, 4, 5, 6, 8}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_11_8 : ∀ a d : ZMod 11, d ≠ 0 →
    ∃ i : Fin 8, a + (i.val : ZMod 11) * d ∉ mask_11_8 := by
  decide +kernel

theorem dilation_11_8 (k N : ℕ) (hk : 88 ≤ k) :
    118 * r k N ≤ 11 * r k (11 * N) := by
  have hc : mask_11_8.card = 8 := by decide +kernel
  simpa only [hc] using mask_dilation k 11 8 N
    (by decide) (by decide) hk mask_11_8 free_11_8

def mask_11_9 : Finset (ZMod 11) := {0, 1, 2, 3, 4, 5, 6, 7}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_11_9 : ∀ a d : ZMod 11, d ≠ 0 →
    ∃ i : Fin 9, a + (i.val : ZMod 11) * d ∉ mask_11_9 := by
  decide +kernel

theorem dilation_11_9 (k N : ℕ) (hk : 99 ≤ k) :
    118 * r k N ≤ 11 * r k (11 * N) := by
  have hc : mask_11_9.card = 8 := by decide +kernel
  simpa only [hc] using mask_dilation k 11 9 N
    (by decide) (by decide) hk mask_11_9 free_11_9

def mask_11_10 : Finset (ZMod 11) := {0, 1, 2, 3, 4, 5, 6, 7, 8}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_11_10 : ∀ a d : ZMod 11, d ≠ 0 →
    ∃ i : Fin 10, a + (i.val : ZMod 11) * d ∉ mask_11_10 := by
  decide +kernel

theorem dilation_11_10 (k N : ℕ) (hk : 110 ≤ k) :
    119 * r k N ≤ 11 * r k (11 * N) := by
  have hc : mask_11_10.card = 9 := by decide +kernel
  simpa only [hc] using mask_dilation k 11 10 N
    (by decide) (by decide) hk mask_11_10 free_11_10

def mask_11_11 : Finset (ZMod 11) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_11_11 : ∀ a d : ZMod 11, d ≠ 0 →
    ∃ i : Fin 11, a + (i.val : ZMod 11) * d ∉ mask_11_11 := by
  decide +kernel

theorem dilation_11_11 (k N : ℕ) (hk : 121 ≤ k) :
    120 * r k N ≤ 11 * r k (11 * N) := by
  have hc : mask_11_11.card = 10 := by decide +kernel
  simpa only [hc] using mask_dilation k 11 11 N
    (by decide) (by decide) hk mask_11_11 free_11_11

def mask_13_2 : Finset (ZMod 13) := {0}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_2 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 2, a + (i.val : ZMod 13) * d ∉ mask_13_2 := by
  decide +kernel

theorem dilation_13_2 (k N : ℕ) (hk : 26 ≤ k) :
    157 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_2.card = 1 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 2 N
    (by decide) (by decide) hk mask_13_2 free_13_2

def mask_13_3 : Finset (ZMod 13) := {0, 1, 3, 4}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_3 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 3, a + (i.val : ZMod 13) * d ∉ mask_13_3 := by
  decide +kernel

theorem dilation_13_3 (k N : ℕ) (hk : 39 ≤ k) :
    160 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_3.card = 4 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 3 N
    (by decide) (by decide) hk mask_13_3 free_13_3

def mask_13_4 : Finset (ZMod 13) := {0, 1, 2, 4, 5, 7}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_4 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 4, a + (i.val : ZMod 13) * d ∉ mask_13_4 := by
  decide +kernel

theorem dilation_13_4 (k N : ℕ) (hk : 52 ≤ k) :
    162 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_4.card = 6 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 4 N
    (by decide) (by decide) hk mask_13_4 free_13_4

def mask_13_5 : Finset (ZMod 13) := {0, 1, 2, 3, 5, 6, 7}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_5 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 5, a + (i.val : ZMod 13) * d ∉ mask_13_5 := by
  decide +kernel

theorem dilation_13_5 (k N : ℕ) (hk : 65 ≤ k) :
    163 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_5.card = 7 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 5 N
    (by decide) (by decide) hk mask_13_5 free_13_5

def mask_13_6 : Finset (ZMod 13) := {0, 1, 2, 3, 4, 6, 7, 9}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_6 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 6, a + (i.val : ZMod 13) * d ∉ mask_13_6 := by
  decide +kernel

theorem dilation_13_6 (k N : ℕ) (hk : 78 ≤ k) :
    164 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_6.card = 8 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 6 N
    (by decide) (by decide) hk mask_13_6 free_13_6

def mask_13_7 : Finset (ZMod 13) := {0, 1, 2, 3, 4, 5, 7, 9, 10}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_7 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 7, a + (i.val : ZMod 13) * d ∉ mask_13_7 := by
  decide +kernel

theorem dilation_13_7 (k N : ℕ) (hk : 91 ≤ k) :
    165 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_7.card = 9 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 7 N
    (by decide) (by decide) hk mask_13_7 free_13_7

def mask_13_8 : Finset (ZMod 13) := {0, 1, 2, 3, 4, 5, 6, 8, 9}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_8 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 8, a + (i.val : ZMod 13) * d ∉ mask_13_8 := by
  decide +kernel

theorem dilation_13_8 (k N : ℕ) (hk : 104 ≤ k) :
    165 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_8.card = 9 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 8 N
    (by decide) (by decide) hk mask_13_8 free_13_8

def mask_13_9 : Finset (ZMod 13) := {0, 1, 2, 3, 4, 5, 6, 7, 9, 10}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_9 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 9, a + (i.val : ZMod 13) * d ∉ mask_13_9 := by
  decide +kernel

theorem dilation_13_9 (k N : ℕ) (hk : 117 ≤ k) :
    166 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_9.card = 10 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 9 N
    (by decide) (by decide) hk mask_13_9 free_13_9

def mask_13_10 : Finset (ZMod 13) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 10}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_10 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 10, a + (i.val : ZMod 13) * d ∉ mask_13_10 := by
  decide +kernel

theorem dilation_13_10 (k N : ℕ) (hk : 130 ≤ k) :
    166 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_10.card = 10 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 10 N
    (by decide) (by decide) hk mask_13_10 free_13_10

def mask_13_11 : Finset (ZMod 13) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_11 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 11, a + (i.val : ZMod 13) * d ∉ mask_13_11 := by
  decide +kernel

theorem dilation_13_11 (k N : ℕ) (hk : 143 ≤ k) :
    166 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_11.card = 10 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 11 N
    (by decide) (by decide) hk mask_13_11 free_13_11

def mask_13_12 : Finset (ZMod 13) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_12 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 12, a + (i.val : ZMod 13) * d ∉ mask_13_12 := by
  decide +kernel

theorem dilation_13_12 (k N : ℕ) (hk : 156 ≤ k) :
    167 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_12.card = 11 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 12 N
    (by decide) (by decide) hk mask_13_12 free_13_12

def mask_13_13 : Finset (ZMod 13) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_13_13 : ∀ a d : ZMod 13, d ≠ 0 →
    ∃ i : Fin 13, a + (i.val : ZMod 13) * d ∉ mask_13_13 := by
  decide +kernel

theorem dilation_13_13 (k N : ℕ) (hk : 169 ≤ k) :
    168 * r k N ≤ 13 * r k (13 * N) := by
  have hc : mask_13_13.card = 12 := by decide +kernel
  simpa only [hc] using mask_dilation k 13 13 N
    (by decide) (by decide) hk mask_13_13 free_13_13

def mask_17_2 : Finset (ZMod 17) := {0}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_2 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 2, a + (i.val : ZMod 17) * d ∉ mask_17_2 := by
  decide +kernel

theorem dilation_17_2 (k N : ℕ) (hk : 34 ≤ k) :
    273 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_2.card = 1 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 2 N
    (by decide) (by decide) hk mask_17_2 free_17_2

def mask_17_3 : Finset (ZMod 17) := {0, 1, 3, 7, 8}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_3 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 3, a + (i.val : ZMod 17) * d ∉ mask_17_3 := by
  decide +kernel

theorem dilation_17_3 (k N : ℕ) (hk : 51 ≤ k) :
    277 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_3.card = 5 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 3 N
    (by decide) (by decide) hk mask_17_3 free_17_3

def mask_17_4 : Finset (ZMod 17) := {0, 1, 2, 4, 10, 12, 13, 14}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_4 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 4, a + (i.val : ZMod 17) * d ∉ mask_17_4 := by
  decide +kernel

theorem dilation_17_4 (k N : ℕ) (hk : 68 ≤ k) :
    280 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_4.card = 8 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 4 N
    (by decide) (by decide) hk mask_17_4 free_17_4

def mask_17_5 : Finset (ZMod 17) := {0, 1, 2, 3, 5, 6, 7, 8, 10}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_5 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 5, a + (i.val : ZMod 17) * d ∉ mask_17_5 := by
  decide +kernel

theorem dilation_17_5 (k N : ℕ) (hk : 85 ≤ k) :
    281 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_5.card = 9 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 5 N
    (by decide) (by decide) hk mask_17_5 free_17_5

def mask_17_6 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 6, 7, 8, 9, 11}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_6 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 6, a + (i.val : ZMod 17) * d ∉ mask_17_6 := by
  decide +kernel

theorem dilation_17_6 (k N : ℕ) (hk : 102 ≤ k) :
    282 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_6.card = 10 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 6 N
    (by decide) (by decide) hk mask_17_6 free_17_6

def mask_17_7 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_7 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 7, a + (i.val : ZMod 17) * d ∉ mask_17_7 := by
  decide +kernel

theorem dilation_17_7 (k N : ℕ) (hk : 119 ≤ k) :
    283 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_7.card = 11 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 7 N
    (by decide) (by decide) hk mask_17_7 free_17_7

def mask_17_8 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_8 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 8, a + (i.val : ZMod 17) * d ∉ mask_17_8 := by
  decide +kernel

theorem dilation_17_8 (k N : ℕ) (hk : 136 ≤ k) :
    283 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_8.card = 11 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 8 N
    (by decide) (by decide) hk mask_17_8 free_17_8

def mask_17_9 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_9 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 9, a + (i.val : ZMod 17) * d ∉ mask_17_9 := by
  decide +kernel

theorem dilation_17_9 (k N : ℕ) (hk : 153 ≤ k) :
    284 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_9.card = 12 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 9 N
    (by decide) (by decide) hk mask_17_9 free_17_9

def mask_17_10 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_10 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 10, a + (i.val : ZMod 17) * d ∉ mask_17_10 := by
  decide +kernel

theorem dilation_17_10 (k N : ℕ) (hk : 170 ≤ k) :
    285 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_10.card = 13 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 10 N
    (by decide) (by decide) hk mask_17_10 free_17_10

def mask_17_11 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_11 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 11, a + (i.val : ZMod 17) * d ∉ mask_17_11 := by
  decide +kernel

theorem dilation_17_11 (k N : ℕ) (hk : 187 ≤ k) :
    285 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_11.card = 13 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 11 N
    (by decide) (by decide) hk mask_17_11 free_17_11

def mask_17_12 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_12 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 12, a + (i.val : ZMod 17) * d ∉ mask_17_12 := by
  decide +kernel

theorem dilation_17_12 (k N : ℕ) (hk : 204 ≤ k) :
    285 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_12.card = 13 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 12 N
    (by decide) (by decide) hk mask_17_12 free_17_12

def mask_17_13 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_13 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 13, a + (i.val : ZMod 17) * d ∉ mask_17_13 := by
  decide +kernel

theorem dilation_17_13 (k N : ℕ) (hk : 221 ≤ k) :
    286 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_13.card = 14 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 13 N
    (by decide) (by decide) hk mask_17_13 free_17_13

def mask_17_14 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_14 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 14, a + (i.val : ZMod 17) * d ∉ mask_17_14 := by
  decide +kernel

theorem dilation_17_14 (k N : ℕ) (hk : 238 ≤ k) :
    286 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_14.card = 14 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 14 N
    (by decide) (by decide) hk mask_17_14 free_17_14

def mask_17_15 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_15 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 15, a + (i.val : ZMod 17) * d ∉ mask_17_15 := by
  decide +kernel

theorem dilation_17_15 (k N : ℕ) (hk : 255 ≤ k) :
    286 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_15.card = 14 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 15 N
    (by decide) (by decide) hk mask_17_15 free_17_15

def mask_17_16 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_16 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 16, a + (i.val : ZMod 17) * d ∉ mask_17_16 := by
  decide +kernel

theorem dilation_17_16 (k N : ℕ) (hk : 272 ≤ k) :
    287 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_16.card = 15 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 16 N
    (by decide) (by decide) hk mask_17_16 free_17_16

def mask_17_17 : Finset (ZMod 17) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem free_17_17 : ∀ a d : ZMod 17, d ≠ 0 →
    ∃ i : Fin 17, a + (i.val : ZMod 17) * d ∉ mask_17_17 := by
  decide +kernel

theorem dilation_17_17 (k N : ℕ) (hk : 289 ≤ k) :
    288 * r k N ≤ 17 * r k (17 * N) := by
  have hc : mask_17_17.card = 16 := by decide +kernel
  simpa only [hc] using mask_dilation k 17 17 N
    (by decide) (by decide) hk mask_17_17 free_17_17

end Erdos142MaskCertificates

