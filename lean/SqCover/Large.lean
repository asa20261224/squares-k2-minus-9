import SqCover.Shift
import SqWall.PerCheck
import SqCover.Theorem
/-! The tables for all containers of side `K ≥ 2 L + 2`, made from the table for `K = 2 L + 3`, and their comparison by a translation. -/
namespace SqCover
open MeasureTheory Set

/-- cell of the table for `2 L + 3` that has the density of cell `i` of the table for `K`: a cell close to a wall keeps its distance to the wall, the others go to the
central column of the pattern -/
def phi (L K i : ℕ) : ℕ :=
  if i < 24 ∨ 12 * K + 24 ≤ i then 0
  else if min (i - 24) (12 * K + 23 - i) < 12 * L then 24 + min (i - 24) (12 * K + 23 - i) else 12 * L + 24 + min (i - 24) (12 * K + 23 - i) % 12
/-- the same for the lines -/
def psi (L K I : ℕ) : ℕ := min (min I (K - I)) L

theorem ofFn_getD {n : ℕ} (f : Fin n → ℕ) {x : ℕ} (h : x < n) : (Array.ofFn f).getD x 0 = f ⟨x, h⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]; simp [h]

/-- a table from a function -/
def mat (n s : ℕ) (f : ℕ → ℕ → ℕ) : Array ℕ := Array.ofFn (n := n * s) fun x => f (x / s) (x % s)

theorem at'_mat {n s i k : ℕ} (f : ℕ → ℕ → ℕ) (hi : i < n) (hk : k < s) : at' (mat n s f) s i k = f i k := by
  have hs : 0 < s := by omega
  have h : i * s + k < n * s := by
    calc i * s + k < i * s + s := by omega
      _ = (i + 1) * s := by ring
      _ ≤ n * s := Nat.mul_le_mul_right _ hi
  have e1 : (i * s + k) / s = i := by rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hk, Nat.add_zero]
  have e2 : (i * s + k) % s = k := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  unfold at' mat
  rw [ofFn_getD _ h]
  simp only [e1, e2]

/-- the table for `K` -/
def tabK (L : ℕ) (T : Tab) (K : ℕ) : Tab where
  K := K
  sc := T.sc
  s := 12 * K + 48
  g := mat (12 * K + 48) (12 * K + 48) fun i k => at' T.g T.s (phi L K i) (phi L K k)
  z := #[]
  f := #[]
  m := #[]
  zp := #[]
  zn := #[]
  c3 := #[]
  ld := mat K (12 * K + 48) fun I k => if I = 0 then 0 else at' T.ld T.s (psi L K I) (phi L K k)
  lz := #[]

theorem g_tabK (L : ℕ) (T : Tab) (K : ℕ) {i k : ℕ} (hi : i < (tabK L T K).s) (hk : k < (tabK L T K).s) : at' (tabK L T K).g (tabK L T K).s i k = at' T.g T.s (phi L K i) (phi L K k) := by
  have e1 : (tabK L T K).s = 12 * K + 48 := rfl
  have e2 : (tabK L T K).g = mat (12 * K + 48) (12 * K + 48) fun i k => at' T.g T.s (phi L K i) (phi L K k) := by simp only [tabK]
  rw [e1] at hi hk
  rw [e1, e2, at'_mat _ hi hk]

theorem ld_tabK (L : ℕ) (T : Tab) (K : ℕ) {I k : ℕ} (hi : I < K) (hk : k < (tabK L T K).s) :
    at' (tabK L T K).ld (tabK L T K).s I k = if I = 0 then 0 else at' T.ld T.s (psi L K I) (phi L K k) := by
  have e1 : (tabK L T K).s = 12 * K + 48 := rfl
  have e2 : (tabK L T K).ld = mat K (12 * K + 48) fun I k => if I = 0 then 0 else at' T.ld T.s (psi L K I) (phi L K k) := by simp only [tabK]
  rw [e1] at hk
  rw [e1, e2, at'_mat _ hi hk]

theorem phi_lt (L K i : ℕ) : phi L K i < 12 * L + 36 := by unfold phi; split_ifs <;> omega
theorem phi_refl {L K i : ℕ} (hi : i < 12 * K + 48) : phi L K (12 * K + 48 - 1 - i) = phi L K i := by
  unfold phi
  by_cases h : i < 24 ∨ 12 * K + 24 ≤ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have : min (12 * K + 48 - 1 - i - 24) (12 * K + 23 - (12 * K + 48 - 1 - i)) = min (i - 24) (12 * K + 23 - i) := by omega
    rw [this]

theorem tabK_sym {L : ℕ} {T : Tab} (hy : TabSym T) (hT : T.K = 2 * L + 3) (K : ℕ) : TabSym (tabK L T K) := by
  have hs : T.s = 24 * L + 84 := by rw [hy.s, hT]; ring
  refine ⟨rfl, fun i hi k hk => ?_, fun i hi k hk => ?_, fun k hk => ?_, fun I hI h0 k hk => ?_, fun I hI k hk => ?_⟩
  · rw [g_tabK L T K hi hk, g_tabK L T K hk hi]
    exact hy.sym _ (by have := phi_lt L K i; omega) _ (by have := phi_lt L K k; omega)
  · rw [g_tabK L T K (by omega) hk, g_tabK L T K hi hk]
    congr 1; exact phi_refl hi
  · rcases Nat.eq_zero_or_pos K with h | h
    · subst h; unfold at'; change (mat 0 _ _).getD _ 0 = 0; unfold mat; simp [Array.getD_eq_getD_getElem?]
    · rw [ld_tabK L T K h hk]; simp
  · have hI : I < K := hI
    change at' (tabK L T K).ld (tabK L T K).s (K - I) k = _
    rw [ld_tabK L T K (by omega) hk, ld_tabK L T K hI hk, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    congr 1; unfold psi; omega
  · have hI : I < K := hI
    rw [ld_tabK L T K hI (by omega), ld_tabK L T K hI hk]
    split_ifs
    · rfl
    · congr 1; exact phi_refl hk

/-- the central columns of the table for `2 L + 3` -/
structure Mid (L : ℕ) (T : Tab) : Prop where
  one : 1 ≤ L
  F1 : ∀ i, 12 * L + 24 ≤ i → i < 12 * L + 60 → ∀ k < 12 * L + 60, at' T.g T.s i k = at' T.g T.s (12 * L + 24 + i % 12) k
  F2 : ∀ u < 12, ∀ k < 12 * L + 60, at' T.g T.s (12 * L + 24 + (11 - u)) k = at' T.g T.s (12 * L + 24 + u) k
  F3 : ∀ k, 24 ≤ k → k < 12 * L + 60 → at' T.g T.s (12 * L + 24) k ≤ at' T.g T.s (12 * L + 23) k
  L0 : ∀ I, L ≤ I → I < L + 4 → ∀ k < 12 * L + 60, at' T.ld T.s I k = at' T.ld T.s L k
  L1 : ∀ I ≤ L, ∀ k, 12 * L + 24 ≤ k → k < 12 * L + 60 → at' T.ld T.s I k = at' T.ld T.s I (12 * L + 24 + k % 12)
  L2 : ∀ I ≤ L, ∀ u < 12, at' T.ld T.s I (12 * L + 24 + (11 - u)) = at' T.ld T.s I (12 * L + 24 + u)
  L3 : ∀ I ≤ L, at' T.ld T.s I (12 * L + 24) ≤ at' T.ld T.s I (12 * L + 23)
  C : ∀ i, 12 * L + 23 ≤ i → i < 12 * L + 36 → ∀ k, 12 * L + 23 ≤ k → k < 12 * L + 36 → T.sc ≤ at' T.g T.s i k

theorem midOK_sound {L : ℕ} {T : Tab} (h : midOK T L = true) : Mid L T := by
  unfold midOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  refine ⟨h0, fun i i0 i1 k hk => ?_, fun u hu k hk => (h1 k hk).1.1.2 u hu, fun k k0 k1 => ((h1 k k1).1.2).resolve_left (by omega), fun I i0 i1 k hk => ?_,
    fun I hI k k0 k1 => ?_, fun I hI u hu => (h2 I (by omega)).1.2 u hu, fun I hI => (h2 I (by omega)).2, fun i i0 i1 k k0 k1 => ?_⟩
  · have := (h1 k hk).1.1.1 (i - (12 * L + 24)) (by omega)
    rwa [show 12 * L + 24 + (i - (12 * L + 24)) = i by omega, show (i - (12 * L + 24)) % 12 = i % 12 by omega] at this
  · have := (h1 k hk).2 (I - L) (by omega)
    rwa [show L + (I - L) = I by omega] at this
  · have := (h2 I (by omega)).1.1 (k - (12 * L + 24)) (by omega)
    rwa [show 12 * L + 24 + (k - (12 * L + 24)) = k by omega, show (k - (12 * L + 24)) % 12 = k % 12 by omega] at this
  · have := h3 (i - (12 * L + 23)) (by omega) (k - (12 * L + 23)) (by omega)
    rwa [show 12 * L + 23 + (i - (12 * L + 23)) = i by omega, show 12 * L + 23 + (k - (12 * L + 23)) = k by omega] at this

/-- cell `i'` of the table for `2 L + 3` corresponds to cell `i` of the table for `K` -/
def Adm (L K i' i : ℕ) : Prop := (i' = i ∧ 24 ≤ i ∧ i < 12 * L + 24) ∨ ((12 * L + 24) ≤ i' ∧ i' < 12 * L + 60 ∧ i % 12 = i' % 12 ∧ (12 * L + 24) ≤ i ∧ i + 12 * L ≤ 12 * K + 24)

theorem phi_adm {L K i' i : ℕ} (hL : 1 ≤ L) (hK : 2 * L + 2 ≤ K) (h : Adm L K i' i) :
    (phi L K i = i' ∧ i' < 12 * L + 24) ∨ ((12 * L + 24) ≤ i' ∧ i' < 12 * L + 60 ∧ ((phi L K i = 12 * L + 24 + i' % 12) ∨ phi L K i = 12 * L + 24 + (11 - i' % 12) ∨ (phi L K i = 12 * L + 23 ∧ i' % 12 = 0))) := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
  · left; refine ⟨?_, h2⟩
    unfold phi
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    omega
  · right; refine ⟨h1, h2, ?_⟩
    unfold phi
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    by_cases h6 : min (i - 24) (12 * K + 23 - i) < 12 * L
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h6)]
      right; right; constructor <;> omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h6)]
      rcases le_total (i - 24) (12 * K + 23 - i) with h7 | h7
      · left; rw [min_eq_left h7]; omega
      · right; left; rw [min_eq_right h7]; omega

variable {L : ℕ} {T : Tab}

theorem col_adm (M : Mid L T) {K i' i : ℕ} (hK : 2 * L + 2 ≤ K) (h : Adm L K i' i) {k : ℕ} (k0 : 24 ≤ k) (k1 : k < 12 * L + 60) : at' T.g T.s i' k ≤ at' T.g T.s (phi L K i) k := by
  rcases phi_adm M.one hK h with ⟨h1, _⟩ | ⟨h1, h2, h3 | h3 | ⟨h3, h4⟩⟩
  · rw [h1]
  · rw [h3, ← M.F1 i' h1 h2 k k1]
  · rw [h3, M.F2 _ (Nat.mod_lt _ (by norm_num)) k k1, ← M.F1 i' h1 h2 k k1]
  · rw [h3, M.F1 i' h1 h2 k k1, h4]; exact M.F3 k k0 k1

theorem Adm.lt {K i' i : ℕ} (h : Adm L K i' i) : 24 ≤ i' ∧ i' < 12 * L + 60 := by rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
theorem phi_ge {K i' i : ℕ} (hL : 1 ≤ L) (hK : 2 * L + 2 ≤ K) (h : Adm L K i' i) : 24 ≤ phi L K i := by
  have := h.lt
  rcases phi_adm hL hK h with ⟨h1, _⟩ | ⟨h1, h2, h3 | h3 | ⟨h3, h4⟩⟩ <;> omega

theorem cell_adm (hy : TabSym T) (hT : T.K = 2 * L + 3) (M : Mid L T) {K i' i k' k : ℕ} (hK : 2 * L + 2 ≤ K) (hi : Adm L K i' i) (hk : Adm L K k' k) :
    at' T.g T.s i' k' ≤ at' T.g T.s (phi L K i) (phi L K k) := by
  have hs : T.s = 24 * L + 84 := by rw [hy.s, hT]; ring
  have a := hi.lt; have b := hk.lt; have c := phi_lt L K i; have d := phi_lt L K k; have e := phi_ge M.one hK hi
  refine (col_adm M hK hi b.1 b.2).trans ?_
  rw [hy.sym _ (by omega) _ (by omega), hy.sym (phi L K i) (by omega) _ (by omega)]
  exact col_adm M hK hk e (by omega)

theorem row_adm (M : Mid L T) {K k' k : ℕ} (hK : 2 * L + 2 ≤ K) (h : Adm L K k' k) {I : ℕ} (hI : I ≤ L) : at' T.ld T.s I k' ≤ at' T.ld T.s I (phi L K k) := by
  rcases phi_adm M.one hK h with ⟨h1, _⟩ | ⟨h1, h2, h3 | h3 | ⟨h3, h4⟩⟩
  · rw [h1]
  · rw [h3, ← M.L1 I hI k' h1 h2]
  · rw [h3, M.L2 I hI _ (Nat.mod_lt _ (by norm_num)), ← M.L1 I hI k' h1 h2]
  · rw [h3, M.L1 I hI k' h1 h2, h4]; exact M.L3 I hI

theorem line_adm (M : Mid L T) {K k' k I' I : ℕ} (hK : 2 * L + 2 ≤ K) (h : Adm L K k' k) (hI : (I' = I ∧ I ≤ L) ∨ (L ≤ I' ∧ I' < L + 4 ∧ L ≤ I ∧ I + L ≤ K)) :
    at' T.ld T.s I' k' ≤ at' T.ld T.s (psi L K I) (phi L K k) := by
  rcases hI with ⟨rfl, h1⟩ | ⟨h1, h2, h3, h4⟩
  · rw [show psi L K I' = I' by unfold psi; omega]; exact row_adm M hK h h1
  · rw [show psi L K I = L by unfold psi; omega, M.L0 I' h1 h2 k' h.lt.2]; exact row_adm M hK h le_rfl
end SqCover
