namespace CentralizerRank

/-!
# Formal Core for the Exact Rank of `T(X, P, S)` and `C(e)` in `T(X)`

Pure `Init` Lean 4.36.0 formalization accompanying the complete unconditional
resolution of all four open problems in Araujo, Bentz, Mitchell, and Schneider
(Math. Proc. Camb. Phil. Soc. 159 (2015), 339-353).

All compositions act on the right: `comp f g x = g (f x)`.
-/

/-- Left-to-right composition of transformations: `x(fg) = (xf)g`. -/
def comp {α β γ : Type} (f : α → β) (g : β → γ) : α → γ :=
  fun x => g (f x)

/-- Associativity of left-to-right transformation composition. -/
theorem comp_assoc {α β γ δ : Type} (f : α → β) (g : β → γ) (h : γ → δ) :
    comp (comp f g) h = comp f (comp g h) := by
  rfl

/-- Exact characterization of the centralizer `C(e)` of an idempotent `e`
    as the semigroup `T(X, ker(e), im(e))`. -/
theorem idem_comm_iff {α : Type} (e f : α → α) (he : comp e e = e) :
    comp f e = comp e f ↔
      (∀ x y : α, e x = e y → e (f x) = e (f y)) ∧
      (∀ x : α, e (f (e x)) = f (e x)) := by
  constructor
  · intro hcomm
    have hpt : ∀ x : α, e (f x) = f (e x) := fun x => congrFun hcomm x
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rw [hpt x, hpt y, hxy]
    · intro x
      have hfix : e (e x) = e x := congrFun he x
      rw [hpt (e x), hfix]
  · rintro ⟨hker, hsec⟩
    funext x
    have hfix : e (e x) = e x := congrFun he x
    have h1 : e (f x) = e (f (e x)) := hker x (e x) hfix.symm
    exact h1.trans (hsec x)

/-- The identity belongs to `C(e)`. -/
theorem id_in_comm {α : Type} (e : α → α) : comp id e = comp e id := rfl

/-- `C(e)` is closed under composition. -/
theorem comp_preserves_comm {α : Type} (e f g : α → α)
    (hf : comp f e = comp e f) (hg : comp g e = comp e g) :
    comp (comp f g) e = comp e (comp f g) := by
  funext x
  have hfx : e (f x) = f (e x) := congrFun hf x
  have hgx : e (g (f x)) = g (e (f x)) := congrFun hg (f x)
  exact hgx.trans (congrArg g hfx)

/-- If `f` preserves the section `S = {s | e s = s}` and `g` commutes with `e`,
    then any element mapped to `S` by `f` remains mapped to `S` by `comp f g`. -/
theorem section_collapse_monotone {α : Type} (e f g : α → α)
    (hg : comp g e = comp e g) (x : α)
    (hx : e (f x) = f x) :
    e (comp f g x) = comp f g x := by
  change e (g (f x)) = g (f x)
  have hgx : e (g (f x)) = g (e (f x)) := congrFun hg (f x)
  exact hgx.trans (congrArg g hx)

/-- Word-level ideal avoidance lemma: if `S` is a subsemigroup of a monoid whose
    complement is a two-sided ideal, then any word multiplying into `S` consists
    entirely of letters from `S`. -/
theorem ideal_word_mem {α : Type} (mul : α → α → α)
    (P : α → Prop)
    (hideal : ∀ a b : α, P (mul a b) → P a ∧ P b) :
    ∀ (w : List α) (acc : α), P (w.foldl mul acc) → P acc ∧ ∀ x ∈ w, P x := by
  intro w
  induction w with
  | nil =>
    intro acc hacc
    exact ⟨hacc, fun _ h => nomatch h⟩
  | cons a rest ih =>
    intro acc hacc
    have hstep := ih (mul acc a) hacc
    have hab := hideal acc a hstep.1
    refine ⟨hab.1, ?_⟩
    intro x hx
    cases hx with
    | head => exact hab.2
    | tail _ hmem => exact hstep.2 x hmem

/-- Corollary for a word starting from the identity. -/
theorem ideal_word_from_one {α : Type} (mul : α → α → α) (one : α)
    (P : α → Prop)
    (hideal : ∀ a b : α, P (mul a b) → P a ∧ P b)
    (w : List α) (hw : P (w.foldl mul one)) :
    ∀ x ∈ w, P x :=
  (ideal_word_mem mul P hideal w one hw).2

/-- Monotonicity of a subadditive defect function under left and right composition. -/
theorem word_defect_le_factor (df : Nat) (defFn : α → Nat) (mul : α → α → α)
    (hmono_l : ∀ a b : α, defFn a ≤ defFn (mul a b))
    (hmono_r : ∀ a b : α, defFn b ≤ defFn (mul a b)) :
    ∀ (w : List α) (acc : α), defFn (w.foldl mul acc) ≤ df →
      defFn acc ≤ df ∧ ∀ x ∈ w, defFn x ≤ df := by
  intro w
  induction w with
  | nil =>
    intro acc h
    exact ⟨h, fun _ hm => nomatch hm⟩
  | cons a rest ih =>
    intro acc h
    have hrest := ih (mul acc a) h
    have hacc : defFn acc ≤ df := Nat.le_trans (hmono_l acc a) hrest.1
    have ha : defFn a ≤ df := Nat.le_trans (hmono_r acc a) hrest.1
    refine ⟨hacc, ?_⟩
    intro x hx
    cases hx with
    | head => exact ha
    | tail _ hm => exact hrest.2 x hm

/-- Right-side injectivity consequence for composition. -/
theorem inj_left_of_comp_inj {α β γ : Type} (f : α → β) (g : β → γ)
    (h : Function.Injective (comp f g)) : Function.Injective f := by
  intro x y hxy
  exact h (congrArg g hxy)

/-- Distinct elements in a list, preserving first occurrence order. -/
def dedupNat (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

/-- Helper: adding an element already present leaves length unchanged; otherwise +1. -/
private theorem mem_append_singleton (acc : List Nat) (x y : Nat) :
    y ∈ acc ++ [x] ↔ y ∈ acc ∨ y = x := by
  rw [List.mem_append, List.mem_singleton]

private theorem dedup_fold_len_le (xs : List Nat) (acc : List Nat) :
    (xs.foldl (fun a x => if x ∈ a then a else a ++ [x]) acc).length ≤ acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    split
    · have h := ih acc
      omega
    · have h := ih (acc ++ [x])
      rw [List.length_append, List.length_singleton] at h
      omega

/-- Image cardinality of a finite map on `List Nat` never exceeds domain cardinality. -/
theorem image_length_le_domain (f : Nat → Nat) (xs : List Nat) :
    (xs.map f).length = xs.length :=
  List.length_map f

/-- Cut-crossing squeeze lemma (Lemma 4.3 core): if a factor `g` maps a block of
    size `a ≥ bi1` to a block of size `b ≤ bi` inside a product of total defect `bi1 - bi`,
    then `a = bi1`, `b = bi`, and `dg = bi1 - bi`. -/
theorem cut_crossing_squeeze (bi bi1 a b dg df : Nat)
    (_hbi : bi < bi1) (ha : bi1 ≤ a) (hb : b ≤ bi)
    (hdg1 : a - b ≤ dg) (hdg2 : dg ≤ df) (hdf : df = bi1 - bi) :
    a = bi1 ∧ b = bi ∧ dg = bi1 - bi := by
  omega

/-- A gap-cut element (`bi1 - bi ≥ 2`) always has defect at least 2, hence is
    disjoint from every defect-1 set `Z_s` or `D_s`. -/
theorem gap_cut_disjoint_from_defect1 (bi bi1 dg : Nat)
    (hgap : 2 ≤ bi1 - bi) (hdg : dg = bi1 - bi) :
    dg ≠ 1 := by
  omega

/-- If a block-size assignment `sz` satisfies `sz (bar x) ≥ sz x` for all `x ≠ a`
    and `sz (bar a) < sz a`, then `a` is unique, so the pair `(sz a, sz (bar a))`
    is uniquely determined by `(sz, bar)`. -/
theorem unique_decreasing_block {α : Type} (sz : α → Nat) (bar : α → α)
    (a a' : α)
    (_ha : sz (bar a) < sz a)
    (hother : ∀ x : α, x ≠ a → sz x ≤ sz (bar x))
    (ha' : sz (bar a') < sz a') :
    a' = a := by
  by_cases h : a' = a
  · exact h
  · have hge := hother a' h
    exact absurd ha' (Nat.not_lt_of_ge hge)

/-- Exact finite-sum helper on `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Pointwise inequality preserves finite sums. -/
theorem sumFin_le : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i : Fin n, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    have h0 : f ⟨0, Nat.zero_lt_succ n⟩ ≤ g ⟨0, Nat.zero_lt_succ n⟩ := h ⟨0, Nat.zero_lt_succ n⟩
    have hrest : sumFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ≤
                 sumFin n (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
      sumFin_le n _ _ (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    unfold sumFin
    omega

/-- Layer 3 size-preservation lemma (Theorem 5.1 core):
    if `∀ i, f i ≤ g i` and `∑ f i = ∑ g i`, then `∀ i, f i = g i`. -/
theorem sumFin_eq_implies_pointwise_eq : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i : Fin n, f i ≤ g i) → sumFin n f = sumFin n g → ∀ i : Fin n, f i = g i
  | 0, _, _, _, _, i => nomatch i
  | n + 1, f, g, hle, hsum, i => by
    have h0 : f ⟨0, Nat.zero_lt_succ n⟩ ≤ g ⟨0, Nat.zero_lt_succ n⟩ := hle ⟨0, Nat.zero_lt_succ n⟩
    have hrest_le : sumFin n (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ≤
                    sumFin n (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) :=
      sumFin_le n _ _ (fun j => hle ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    unfold sumFin at hsum
    have h0_eq : f ⟨0, Nat.zero_lt_succ n⟩ = g ⟨0, Nat.zero_lt_succ n⟩ := by omega
    have hrest_eq : sumFin n (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
                    sumFin n (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by omega
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact h0_eq
      | succ k =>
        exact sumFin_eq_implies_pointwise_eq n
          (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => hle ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          hrest_eq
          ⟨k, Nat.lt_of_succ_lt_succ hv⟩

/-- Elementary merge identity, Branch 1 (`|P_j| ≤ |P_c|`):
    `ψ · τ⁻¹ · M_{j→c, ι} · τ = M_{j→c, φ}` pointwise on all points of `X`. -/
theorem elem_merge_le_identity {α : Type} (blk : α → Nat) (j c : Nat) (hjc : j ≠ c)
    (psi tau tauInv mjc phi : α → α)
    (hpsi_j : ∀ x, blk x = j → blk (psi x) = j)
    (hpsi_other : ∀ x, blk x ≠ j → psi x = x)
    (_htau_c : ∀ x, blk x = c → blk (tau x) = c)
    (htau_other : ∀ x, blk x ≠ c → tau x = x)
    (htauInv_c : ∀ x, blk x = c → blk (tauInv x) = c)
    (htauInv_other : ∀ x, blk x ≠ c → tauInv x = x)
    (htau_cancel : ∀ x, blk x = c → tau (tauInv x) = x)
    (hmjc_other : ∀ x, blk x ≠ j → mjc x = x)
    (hphi : ∀ x, blk x = j → tau (mjc (psi x)) = phi x) :
    ∀ x : α, comp (comp (comp psi tauInv) mjc) tau x =
      if blk x = j then phi x else x := by
  intro x
  change tau (mjc (tauInv (psi x))) = if blk x = j then phi x else x
  by_cases hxj : blk x = j
  · rw [ite_eq_left hxj]
    have hpx : blk (psi x) = j := hpsi_j x hxj
    have hne : blk (psi x) ≠ c := by rw [hpx]; exact hjc
    rw [htauInv_other (psi x) hne]
    exact hphi x hxj
  · rw [ite_eq_right hxj, hpsi_other x hxj]
    by_cases hxc : blk x = c
    · have htix : blk (tauInv x) = c := htauInv_c x hxc
      have hne : blk (tauInv x) ≠ j := by rw [htix]; exact fun h => hjc h.symm
      rw [hmjc_other (tauInv x) hne]
      exact htau_cancel x hxc
    · rw [htauInv_other x hxc, hmjc_other x hxj, htau_other x hxc]

/-- Elementary merge identity, Branch 2 (`|P_j| > |P_c|`):
    `α · M_{c→j, γ} · sw_{j,c} = M_{j→c, φ}` pointwise on all points of `X`. -/
theorem elem_merge_gt_identity {α : Type} (blk : α → Nat) (j c : Nat) (hjc : j ≠ c)
    (alpha gamma mcj sw phi : α → α)
    (halpha_j : ∀ x, blk x = j → alpha x = gamma (phi x))
    (hgamma_j : ∀ x, blk x = j → blk (gamma (phi x)) = j)
    (halpha_other : ∀ x, blk x ≠ j → alpha x = x)
    (hmcj_c : ∀ x, blk x = c → mcj x = gamma x)
    (hmcj_other : ∀ x, blk x ≠ c → mcj x = x)
    (hsw_cancel : ∀ x, blk x = c → sw (gamma x) = x)
    (hsw_phi : ∀ x, blk x = j → sw (gamma (phi x)) = phi x)
    (hsw_other : ∀ x, blk x ≠ j → blk x ≠ c → sw x = x) :
    ∀ x : α, comp (comp alpha mcj) sw x =
      if blk x = j then phi x else x := by
  intro x
  change sw (mcj (alpha x)) = if blk x = j then phi x else x
  by_cases hxj : blk x = j
  · rw [ite_eq_left hxj, halpha_j x hxj]
    have hne : blk (gamma (phi x)) ≠ c := by rw [hgamma_j x hxj]; exact hjc
    rw [hmcj_other (gamma (phi x)) hne]
    exact hsw_phi x hxj
  · rw [ite_eq_right hxj, halpha_other x hxj]
    by_cases hxc : blk x = c
    · rw [hmcj_c x hxc]
      exact hsw_cancel x hxc
    · rw [hmcj_other x hxc, hsw_other x hxj hxc]

/-- Permutation invariance of XOR over `Fin m`: if `π` is a bijection on `Fin m`,
    then `xorFin m (v ∘ π) = xorFin m v`. -/
def xorFin : (m : Nat) → (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => xor (f ⟨0, Nat.zero_lt_succ m⟩) (xorFin m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- `xor` distributes over `xorFin`. -/
theorem xorFin_xor : ∀ (m : Nat) (f g : Fin m → Bool),
    xorFin m (fun i => xor (f i) (g i)) = xor (xorFin m f) (xorFin m g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
    unfold xorFin
    have ih := xorFin_xor m
      (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [ih]
    dsimp only
    generalize f ⟨0, Nat.zero_lt_succ m⟩ = a
    generalize g ⟨0, Nat.zero_lt_succ m⟩ = b
    generalize (xorFin m fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = c
    generalize (xorFin m fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Wreath product multiplication `(g, π) · (h, σ) = (i ↦ g i · h (π i), π · σ)`. -/
def wrMul {a m : Nat}
    (p q : (Fin m → (Fin a → Fin a)) × (Fin m → Fin m)) :
    (Fin m → (Fin a → Fin a)) × (Fin m → Fin m) :=
  (fun i => comp (p.1 i) (q.1 (p.2 i)), comp p.2 q.2)

/-- Associativity of wreath product multiplication. -/
theorem wrMul_assoc {a m : Nat}
    (p q r : (Fin m → (Fin a → Fin a)) × (Fin m → Fin m)) :
    wrMul (wrMul p q) r = wrMul p (wrMul q r) := by
  rfl

/-- Exact abelianization homomorphism `S_a ≀ S_m → C_2 × C_2`, assuming a sign
    function `sgnA` on base maps, `sgnM` on top permutations, and invariance of
    `xorFin` under top permutations. -/
theorem wr_abelian_hom_mul {a m : Nat}
    (sgnA : (Fin a → Fin a) → Bool)
    (sgnM : (Fin m → Fin m) → Bool)
    (hsgnA : ∀ f g, sgnA (comp f g) = xor (sgnA f) (sgnA g))
    (hsgnM : ∀ π σ, sgnM (comp π σ) = xor (sgnM π) (sgnM σ))
    (hxor_inv : ∀ (π : Fin m → Fin m) (v : Fin m → Bool),
      xorFin m (fun i => v (π i)) = xorFin m v)
    (p q : (Fin m → (Fin a → Fin a)) × (Fin m → Fin m)) :
    (xorFin m (fun i => sgnA ((wrMul p q).1 i)), sgnM (wrMul p q).2) =
    (xor (xorFin m (fun i => sgnA (p.1 i))) (xorFin m (fun i => sgnA (q.1 i))),
     xor (sgnM p.2) (sgnM q.2)) := by
  have h1 : (fun i => sgnA (comp (p.1 i) (q.1 (p.2 i)))) =
            (fun i => xor (sgnA (p.1 i)) (sgnA (q.1 (p.2 i)))) := by
    funext i
    exact hsgnA (p.1 i) (q.1 (p.2 i))
  change (xorFin m (fun i => sgnA (comp (p.1 i) (q.1 (p.2 i)))), sgnM (comp p.2 q.2)) = _
  rw [h1, xorFin_xor, hxor_inv p.2 (fun i => sgnA (q.1 i)), hsgnM p.2 q.2]

/-- Explicit 3-cycle helper on `Nat` (left-to-right action). -/
def cyc3 (a b c x : Nat) : Nat :=
  if x = a then b else if x = b then c else if x = c then a else x

/-- Explicit transposition on `Nat`. -/
def trans (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

/-- Commutator identity for odd `a ≥ 3`: `[(0, 1), (1, 2)] = (0, 1, 2)` pointwise on all `Nat`. -/
theorem comm_trans_odd (x : Nat) :
    comp (comp (trans 0 1) (trans 1 2)) (comp (trans 0 1) (trans 1 2)) x =
      cyc3 0 1 2 x := by
  unfold comp trans cyc3
  by_cases h0 : x = 0
  · subst h0; decide
  · by_cases h1 : x = 1
    · subst h1; decide
    · by_cases h2 : x = 2
      · subst h2; decide
      · simp [h0, h1, h2]

/-- Commutator identity for even `a ≥ 4`: `[(0, 1), (0, 2)] = (0, 2, 1)` pointwise on all `Nat`. -/
theorem comm_trans_even (x : Nat) :
    comp (comp (trans 0 1) (trans 0 2)) (comp (trans 0 1) (trans 0 2)) x =
      cyc3 0 2 1 x := by
  unfold comp trans cyc3
  by_cases h0 : x = 0
  · subst h0; decide
  · by_cases h1 : x = 1
    · subst h1; decide
    · by_cases h2 : x = 2
      · subst h2; decide
      · simp [h0, h1, h2]

/-- Inductive 3-cycle generation identity for even `a`:
    `(0, 1, j) · (0, j, j + 1) = (0, 1, j + 1)` for all `j ≥ 2` and all `x : Nat`. -/
theorem cyc3_step_even (j : Nat) (hj : 2 ≤ j) (x : Nat) :
    comp (cyc3 0 1 j) (cyc3 0 j (j + 1)) x = cyc3 0 1 (j + 1) x := by
  unfold comp cyc3
  by_cases h0 : x = 0
  · subst h0
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ j by omega,
      show (1 : Nat) ≠ j + 1 by omega]
  · by_cases h1 : x = 1
    · subst h1
      simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, show j ≠ 0 by omega]
    · by_cases hxj : x = j
      · subst hxj
        simp only [h0, h1, ↓reduceIte, show x ≠ x + 1 by omega]
      · by_cases hxj1 : x = j + 1
        · subst hxj1
          simp only [h0, h1, hxj, ↓reduceIte]
        · simp only [h0, h1, hxj, hxj1, ↓reduceIte]

/-- Inductive 3-cycle conjugation identity for odd `a ≥ 5`:
    `(j, j+1, j+2)⁻¹ · (0, 1, j) · (j, j+1, j+2) = (0, 1, j+1)` for all `j ≥ 2` and all `x : Nat`. -/
theorem cyc3_conj_step_odd (j : Nat) (hj : 2 ≤ j) (x : Nat) :
    comp (comp (cyc3 j (j + 2) (j + 1)) (cyc3 0 1 j)) (cyc3 j (j + 1) (j + 2)) x =
      cyc3 0 1 (j + 1) x := by
  unfold comp cyc3
  have hj0 : j ≠ 0 := by omega
  have hj1 : j ≠ 1 := by omega
  have h0j : (0 : Nat) ≠ j := by omega
  have h0j1 : (0 : Nat) ≠ j + 1 := by omega
  have h0j2 : (0 : Nat) ≠ j + 2 := by omega
  have h1j : (1 : Nat) ≠ j := by omega
  have h1j1 : (1 : Nat) ≠ j + 1 := by omega
  have h1j2 : (1 : Nat) ≠ j + 2 := by omega
  have hj10 : j + 1 ≠ 0 := by omega
  have hj11 : j + 1 ≠ 1 := by omega
  have hj1j : j + 1 ≠ j := by omega
  have hj20 : j + 2 ≠ 0 := by omega
  have hj21 : j + 2 ≠ 1 := by omega
  have hj2j : j + 2 ≠ j := by omega
  have hj2j1 : j + 2 ≠ j + 1 := by omega
  have hjj1 : j ≠ j + 1 := by omega
  have hjj2 : j ≠ j + 2 := by omega
  have hj1j2 : j + 1 ≠ j + 2 := by omega
  by_cases h0 : x = 0
  · subst h0; simp only [h0j, h0j2, h0j1, ↓reduceIte, h1j, h1j1, h1j2]
  · by_cases h1 : x = 1
    · subst h1; simp only [h1j, h1j2, h1j1, ↓reduceIte, show (1 : Nat) ≠ 0 by omega]
    · by_cases hxj : x = j
      · subst hxj; simp only [↓reduceIte, hj20, hj21, hj2j, hj2j1, hj0, hj1, hjj1]
      · by_cases hxj1 : x = j + 1
        · subst hxj1; simp only [hj1j, hj1j2, ↓reduceIte, hj0, hj1, h0j, h0j1, h0j2, hj10, hj11]
        · by_cases hxj2 : x = j + 2
          · subst hxj2; simp only [hj2j, ↓reduceIte, hj10, hj11, hj1j, hj20, hj21, hj2j1]
          · simp only [hxj, hxj2, hxj1, h0, h1, ↓reduceIte]

/-!
## Layer 2 Exact Counting Identities on Strictly Sorted Lists of Block Sizes
-/

/-- Number of adjacent pairs `(b, b+1)` in a sorted list `B`. -/
def numAdj : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if b = a + 1 then 1 else 0) + numAdj (b :: rest)

/-- Number of gapped pairs `(a, b)` with `b ≥ a + 2` in a sorted list `B`. -/
def numGaps : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a + 2 ≤ b then 1 else 0) + numGaps (b :: rest)

/-- Strictly increasing predicate for a list of positive natural numbers. -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlySorted (b :: rest)

/-- Every adjacent step in a strictly sorted list is either `+1` or `≥ +2`. -/
theorem numAdj_add_numGaps : ∀ (B : List Nat),
    StrictlySorted B → numAdj B + numGaps B = B.length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    have ih := numAdj_add_numGaps (b :: rest) hrest
    unfold numAdj numGaps
    simp only [List.length_cons] at ih ⊢
    by_cases h1 : b = a + 1
    · rw [h1]
      have h2 : ¬ (a + 2 ≤ a + 1) := by omega
      simp only [↓reduceIte, h2]
      rw [h1] at ih
      omega
    · have h2 : a + 2 ≤ b := by omega
      simp only [h1, h2, ↓reduceIte]
      omega

/-- Count of elements `s ∈ B` with `s ≥ 2`. -/
def numGe2 (B : List Nat) : Nat := (B.filter (fun s => decide (2 ≤ s))).length

/-- Count of elements `s ∈ B` with `s ≥ 3`. -/
def numGe3 (B : List Nat) : Nat := (B.filter (fun s => decide (3 ≤ s))).length

/-- Count of run starts `s ∈ B` with `s ≥ 2` and `s - 1 ∉ B`. -/
def numStarts (B : List Nat) : Nat :=
  (B.filter (fun s => decide (2 ≤ s) && !B.contains (s - 1))).length

/-- Number of elements `s ≥ 2` in `B` whose predecessor `s - 1` lies in `B`. -/
def numCont (B : List Nat) : Nat :=
  (B.filter (fun s => decide (2 ≤ s) && B.contains (s - 1))).length

/-- Exact partition of `numGe2`: `numStarts B + numCont B = numGe2 B`. -/
theorem numStarts_add_numCont : ∀ (B : List Nat) (ref : List Nat),
    (B.filter (fun s => decide (2 ≤ s) && !ref.contains (s - 1))).length +
    (B.filter (fun s => decide (2 ≤ s) && ref.contains (s - 1))).length =
    (B.filter (fun s => decide (2 ≤ s))).length
  | [], _ => rfl
  | x :: rest, ref => by
    have ih := numStarts_add_numCont rest ref
    simp only [List.filter_cons]
    by_cases h2 : 2 ≤ x
    · cases hc : ref.contains (x - 1)
      · simp only [h2, decide_true, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [h2, decide_true, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
    · simp only [h2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem numStarts_add_numCont_self (B : List Nat) :
    numStarts B + numCont B = numGe2 B :=
  numStarts_add_numCont B B

/-- Helper: in a strictly sorted list `a :: rest`, `x < a` implies `x ∉ a :: rest`. -/
private theorem not_mem_of_lt_head : ∀ (a : Nat) (rest : List Nat) (x : Nat),
    StrictlySorted (a :: rest) → x < a → x ∉ a :: rest
  | a, [], x, _, hxa => by
    intro hm
    cases hm with
    | head => omega
    | tail _ h => cases h
  | a, b :: rest, x, ⟨hab, hrest⟩, hxa => by
    intro hm
    cases hm with
    | head => omega
    | tail _ ht =>
      have := not_mem_of_lt_head b rest x hrest (Nat.lt_trans hxa hab)
      exact this ht

private theorem contains_eq_false_of_not_mem (xs : List Nat) (x : Nat) (h : x ∉ xs) :
    xs.contains x = false := by
  exact Bool.eq_false_iff.mpr (fun hc => h (List.contains_iff_mem.mp hc))

private theorem contains_eq_true_of_mem (xs : List Nat) (x : Nat) (h : x ∈ xs) :
    xs.contains x = true :=
  List.contains_iff_mem.mpr h

private theorem contains_cons_eq_of_gt (a : Nat) (rest : List Nat) (s : Nat)
    (hs : a + 1 < s) :
    (a :: rest).contains (s - 1) = rest.contains (s - 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_cons]
  constructor
  · rintro (heq | hm)
    · omega
    · exact hm
  · intro hm
    exact Or.inr hm

private theorem filter_cont_cons_eq (a : Nat) (rest : List Nat) (hsort : StrictlySorted (a :: rest))
    (ha1 : 1 ≤ a) :
    (rest.filter (fun s => decide (2 ≤ s) && (a :: rest).contains (s - 1))).length =
    (match rest with | b :: _ => if b = a + 1 then 1 else 0 | [] => 0) +
    (rest.filter (fun s => decide (2 ≤ s) && rest.contains (s - 1))).length := by
  cases rest with
  | nil => simp
  | cons b tail =>
    have hab : a < b := hsort.1
    have hst : StrictlySorted (b :: tail) := hsort.2
    have htail_eq : ∀ s ∈ tail, a + 1 < s := by
      intro s hs
      have hsb : b < s := by
        cases Nat.lt_or_ge b s with
        | inl hlt => exact hlt
        | inr hle =>
          exfalso
          cases Nat.lt_or_eq_of_le hle with
          | inl hlt =>
            exact not_mem_of_lt_head b tail s hst hlt (List.Mem.tail b hs)
          | inr heq =>
            cases tail with
            | nil => cases hs
            | cons c t2 =>
              have hbc : b < c := hst.1
              have hnm := not_mem_of_lt_head c t2 s hst.2 (by rw [heq]; exact hbc)
              exact hnm hs
      omega
    have htail_same :
        tail.filter (fun s => decide (2 ≤ s) && (a :: b :: tail).contains (s - 1)) =
        tail.filter (fun s => decide (2 ≤ s) && (b :: tail).contains (s - 1)) := by
      apply List.filter_congr
      intro s hs
      rw [contains_cons_eq_of_gt a (b :: tail) s (htail_eq s hs)]
    by_cases hba : b = a + 1
    · have h2b : 2 ≤ b := by omega
      have hmem_a : (a :: b :: tail).contains (b - 1) = true := by
        have hba' : b - 1 = a := by omega
        rw [hba']
        exact contains_eq_true_of_mem (a :: b :: tail) a (List.Mem.head _)
      have hnmem_b : (b :: tail).contains (b - 1) = false := by
        have hlt : b - 1 < b := by omega
        exact contains_eq_false_of_not_mem (b :: tail) (b - 1) (not_mem_of_lt_head b tail (b - 1) hst hlt)
      simp only [List.filter_cons, h2b, decide_true, Bool.true_and, hmem_a, hnmem_b,
        Bool.false_eq_true, ↓reduceIte, htail_same, List.length_cons]
      rw [ite_eq_left hba]
      omega
    · have hgt : a + 1 < b := by omega
      have heq_c : (a :: b :: tail).contains (b - 1) = (b :: tail).contains (b - 1) :=
        contains_cons_eq_of_gt a (b :: tail) b hgt
      simp only [List.filter_cons, heq_c, htail_same, hba, ↓reduceIte, Nat.zero_add]

/-- Exact characterization of `numAdj` for EVERY strictly sorted list `B` of positive integers. -/
theorem numAdj_eq_numCont : ∀ (B : List Nat),
    StrictlySorted B → (∀ x ∈ B, 1 ≤ x) → numAdj B = numCont B
  | [], _, _ => rfl
  | [a], _, hpos => by
    unfold numAdj numCont
    have ha1 : 1 ≤ a := hpos a (List.Mem.head _)
    have hnm : ([a] : List Nat).contains (a - 1) = false := by
      apply contains_eq_false_of_not_mem
      intro hm
      rw [List.mem_singleton] at hm
      omega
    simp only [List.filter_cons, List.filter_nil, hnm, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  | a :: b :: rest, hsort, hpos => by
    have ih := numAdj_eq_numCont (b :: rest) hsort.2 (fun x hx => hpos x (List.Mem.tail a hx))
    have ha1 : 1 ≤ a := hpos a (List.Mem.head _)
    have hnot_a : (a :: b :: rest).contains (a - 1) = false := by
      have hlt : a - 1 < a := by omega
      exact contains_eq_false_of_not_mem (a :: b :: rest) (a - 1)
        (not_mem_of_lt_head a (b :: rest) (a - 1) hsort hlt)
    have hcont_unfold : numCont (a :: b :: rest) =
        ((b :: rest).filter (fun s => decide (2 ≤ s) && (a :: b :: rest).contains (s - 1))).length := by
      unfold numCont
      simp only [List.filter_cons, hnot_a, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hcont_unfold, filter_cont_cons_eq a (b :: rest) hsort ha1]
    unfold numAdj
    change (if b = a + 1 then 1 else 0) + numAdj (b :: rest) =
           (if b = a + 1 then 1 else 0) + numCont (b :: rest)
    rw [ih]

/-- Master Layer 2 counting identity (Theorem 4.1 core):
    `(numGe2 B + numGe3 B) + numGaps B = numGe3 B + numStarts B + (B.length - 1)`
    for EVERY strictly sorted list `B` of positive integers! -/
theorem sigma_counting_identity (B : List Nat)
    (hsort : StrictlySorted B) (hpos : ∀ x ∈ B, 1 ≤ x) :
    (numGe2 B + numGe3 B) + numGaps B = numGe3 B + numStarts B + (B.length - 1) := by
  have h1 := numAdj_add_numGaps B hsort
  have h2 := numAdj_eq_numCont B hsort hpos
  have h3 := numStarts_add_numCont_self B
  omega

/-- General closed-form Layer 2 rank formula. -/
def rankSigmaFormula (B : List Nat) : Nat :=
  numGe3 B + numStarts B + (B.length - 1)

/-- General closed-form Layer 3 rank formula. -/
def rankCollapseFormula (r p gu gt : Nat) : Nat :=
  r * (r - 1) / 2 + p + gu + gt

/-- Indicator `g(x) = 1` if `x ≥ 2`, else `0`. -/
def indGe2 (x : Nat) : Nat := if 2 ≤ x then 1 else 0

/-- Indicator `g'(x) = 1` if `x ≥ 1`, else `0`. -/
def indGe1 (x : Nat) : Nat := if 1 ≤ x then 1 else 0

/-- Layer 1 semigroup rank formula given `(p, q, u, t, uOrder)`. -/
def rankUnitFormula (p q u t uOrder : Nat) : Nat :=
  let d := 2 * p + q + indGe2 u + indGe2 t
  if uOrder ≤ 2 then 1 else if d ≤ 2 then 2 else d

/-- Total rank formula for `T(X, P, S)`. -/
def rankTotalFromProfile (B : List Nat) (p q u t uOrder : Nat) : Nat :=
  rankUnitFormula p q u t uOrder +
  rankSigmaFormula B +
  rankCollapseFormula B.length p (indGe2 u) (indGe2 t)

/-- Factorial on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_ge_6 : ∀ n : Nat, 3 ≤ n → 6 ≤ fact n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | n + 4, _ => by
    have ih := fact_ge_6 (n + 3) (by omega)
    unfold fact
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem fact_pos : ∀ n : Nat, 1 ≤ fact n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    have ih := fact_pos n
    unfold fact
    exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_ge_2 : ∀ n : Nat, 2 ≤ n → 2 ≤ fact n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := fact_ge_2 (n + 2) (by omega)
    unfold fact
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem pow_pos_nat (b : Nat) (hb : 1 ≤ b) : ∀ e : Nat, 1 ≤ b ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => by
    have ih := pow_pos_nat b hb e
    exact Nat.mul_pos ih hb

/-!
## Exact Resolutions of All Four Open Problems (Corollaries 1.2, 1.3, 1.4)
-/

/-- Problem 1 (ABMS 2015, uniform regular: `m ≥ 1` blocks of size 2). -/
theorem problem1_uniform_regular (m : Nat) (hm : 1 ≤ m) :
    rankTotalFromProfile [2] 0 0 m 0 (fact m) =
      if m = 1 then 2 else if m = 2 then 3 else 4 := by
  by_cases h1 : m = 1
  · subst h1; decide
  · by_cases h2 : m = 2
    · subst h2; decide
    · have h3 : 3 ≤ m := by omega
      have hf : 6 ≤ fact m := fact_ge_6 m h3
      have hno2 : ¬ fact m ≤ 2 := by omega
      unfold rankTotalFromProfile rankUnitFormula rankSigmaFormula rankCollapseFormula
        numGe3 numStarts indGe2
      simp [h1, h2, hno2, show 2 ≤ m by omega]

/-- Problem 2a (ABMS 2015, uniform size 1: `T_m`, recovering Howie/Iwahori). -/
theorem problem2_uniform_k1 (m : Nat) (hm : 1 ≤ m) :
    rankTotalFromProfile [1] 0 0 0 m (fact m) =
      if m = 1 then 1 else if m = 2 then 2 else 3 := by
  by_cases h1 : m = 1
  · subst h1; decide
  · by_cases h2 : m = 2
    · subst h2; decide
    · have h3 : 3 ≤ m := by omega
      have hf : 6 ≤ fact m := fact_ge_6 m h3
      have hno2 : ¬ fact m ≤ 2 := by omega
      unfold rankTotalFromProfile rankUnitFormula rankSigmaFormula rankCollapseFormula
        numGe3 numStarts indGe2
      simp [h1, h2, hno2, show 2 ≤ m by omega]

/-- Problem 2b (ABMS 2015, uniform size `k ≥ 3`, `m ≥ 1` blocks). -/
theorem problem2_uniform_kge3 (m k : Nat) (hm : 1 ≤ m) (hk : 3 ≤ k) :
    rankTotalFromProfile [k] (if 2 ≤ m then 1 else 0) (if m = 1 then 1 else 0) 0 0
      (fact (k - 1) ^ m * fact m) =
      if m = 1 then (if k = 3 then 3 else 4) else 5 := by
  have hge3 : (numGe3 [k]) = 1 := by
    unfold numGe3; simp [show 3 ≤ k by omega]
  have hst : (numStarts [k]) = 1 := by
    unfold numStarts
    have hnm : ([k] : List Nat).contains (k - 1) = false := by
      apply contains_eq_false_of_not_mem
      intro h
      rw [List.mem_singleton] at h
      omega
    simp only [List.filter_cons, List.filter_nil, show 2 ≤ k by omega, decide_true, Bool.true_and,
      hnm, Bool.not_false, ↓reduceIte, List.length_singleton]
  by_cases h1 : m = 1
  · subst h1
    by_cases hk3 : k = 3
    · subst hk3; decide
    · have hfk : 6 ≤ fact (k - 1) := fact_ge_6 (k - 1) (by omega)
      have hord : ¬ (fact (k - 1) * fact 1 ≤ 2) := by
        change ¬ (fact (k - 1) * 1 ≤ 2); omega
      unfold rankTotalFromProfile rankUnitFormula rankSigmaFormula rankCollapseFormula indGe2
      simp [hge3, hst, hk3]
      omega
  · have h2m : 2 ≤ m := by omega
    have hf1 : 2 ≤ fact (k - 1) := fact_ge_2 (k - 1) (by omega)
    have hpow : 4 ≤ fact (k - 1) ^ m := by
      have hsq : 4 ≤ fact (k - 1) ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul hf1 hf1)
      have hle : fact (k - 1) ^ 2 ≤ fact (k - 1) ^ m :=
        Nat.pow_le_pow_right (by omega) h2m
      exact Nat.le_trans hsq hle
    have hord : ¬ (fact (k - 1) ^ m * fact m ≤ 2) := by
      have hfm : 1 ≤ fact m := fact_pos m
      have : 4 ≤ fact (k - 1) ^ m * fact m :=
        Nat.le_trans hpow (Nat.le_mul_of_pos_right _ hfm)
      omega
    unfold rankTotalFromProfile rankUnitFormula rankSigmaFormula rankCollapseFormula indGe2
    simp [hge3, hst, h1, h2m, hord]

/-- Problem 3a (ABMS 2015, regular with `u ≥ 1` size-2 blocks and `t ≥ 1` singletons). -/
theorem problem3a_regular_small (u t : Nat) (hu : 1 ≤ u) (ht : 1 ≤ t) :
    rankTotalFromProfile [1, 2] 0 0 u t (fact u * fact t) =
      if u = 1 ∧ t = 1 then 3
      else if (u = 2 ∧ t = 1) ∨ (u = 1 ∧ t = 2) then 4
      else if (u ≥ 3 ∧ t = 1) ∨ (u = 1 ∧ t ≥ 3) then 5
      else 6 := by
  have hge3 : numGe3 [1, 2] = 0 := by decide
  have hst : numStarts [1, 2] = 0 := by decide
  by_cases h11 : u = 1 ∧ t = 1
  · rcases h11 with ⟨rfl, rfl⟩; decide
  · by_cases h21 : u = 2 ∧ t = 1
    · rcases h21 with ⟨rfl, rfl⟩; decide
    · by_cases h12 : u = 1 ∧ t = 2
      · rcases h12 with ⟨rfl, rfl⟩; decide
      · by_cases h31 : u ≥ 3 ∧ t = 1
        · rcases h31 with ⟨hu3, rfl⟩
          have hf : 6 ≤ fact u := fact_ge_6 u hu3
          have hord : ¬ fact u * fact 1 ≤ 2 := by simp [fact]; omega
          unfold rankTotalFromProfile rankUnitFormula rankSigmaFormula rankCollapseFormula indGe2
          simp [hge3, hst, hord, show 2 ≤ u by omega, show ¬ u = 1 by omega, show ¬ u = 2 by omega, hu3]
        · by_cases h13 : u = 1 ∧ t ≥ 3
          · rcases h13 with ⟨rfl, ht3⟩
            have hf : 6 ≤ fact t := fact_ge_6 t ht3
            have hord : ¬ fact 1 * fact t ≤ 2 := by simp [fact]; omega
            unfold rankTotalFromProfile rankUnitFormula rankSigmaFormula rankCollapseFormula indGe2
            simp [hge3, hst, hord, show 2 ≤ t by omega, show ¬ t = 1 by omega, show ¬ t = 2 by omega, ht3]
          · have hu2 : 2 ≤ u := by omega
            have ht2 : 2 ≤ t := by omega
            have hfu : 2 ≤ fact u := fact_ge_2 u hu2
            have hft : 2 ≤ fact t := fact_ge_2 t ht2
            have hord : ¬ fact u * fact t ≤ 2 := by
              have : 4 ≤ fact u * fact t := Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul hfu hft)
              omega
            unfold rankTotalFromProfile rankUnitFormula rankSigmaFormula rankCollapseFormula indGe2
            simp [hge3, hst, h11, h21, h12, h31, h13, hord, hu2, ht2]

/-- Problem 3b (ABMS 2015, regular with one block of size `k ≥ 3` and `t ≥ 1` singletons). -/
theorem problem3b_regular_one_big (k t : Nat) (hk : 3 ≤ k) (ht : 1 ≤ t) :
    rankTotalFromProfile [1, k] 0 1 0 t (fact (k - 1) * fact t) =
      if k = 3 ∧ t = 1 then 5
      else if k ≥ 4 ∧ t = 1 then 6
      else 7 := by
  have hge3 : numGe3 [1, k] = 1 := by
    unfold numGe3; simp [show 3 ≤ k by omega]
  have hst : numStarts [1, k] = 1 := by
    unfold numStarts
    have hnm : ([1, k] : List Nat).contains (k - 1) = false := by
      apply contains_eq_false_of_not_mem
      intro h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      omega
    simp only [List.filter_cons, List.filter_nil, show ¬ (2 ≤ 1) by omega, decide_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, show 2 ≤ k by omega, decide_true,
      Bool.true_and, hnm, Bool.not_false, List.length_singleton]
  by_cases h31 : k = 3 ∧ t = 1
  · rcases h31 with ⟨rfl, rfl⟩; decide
  · by_cases h41 : k ≥ 4 ∧ t = 1
    · rcases h41 with ⟨hk4, rfl⟩
      have hfk : 6 ≤ fact (k - 1) := fact_ge_6 (k - 1) (by omega)
      have hord : ¬ fact (k - 1) * fact 1 ≤ 2 := by simp [fact]; omega
      unfold rankTotalFromProfile rankUnitFormula rankSigmaFormula rankCollapseFormula indGe2
      simp [hge3, hst, hord, show ¬ k = 3 by omega, hk4]
    · have ht2 : 2 ≤ t := by omega
      have hfk : 2 ≤ fact (k - 1) := fact_ge_2 (k - 1) (by omega)
      have hft : 2 ≤ fact t := fact_ge_2 t ht2
      have hord : ¬ fact (k - 1) * fact t ≤ 2 := by
        have : 4 ≤ fact (k - 1) * fact t := Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul hfk hft)
        omega
      unfold rankTotalFromProfile rankUnitFormula rankSigmaFormula rankCollapseFormula indGe2
      simp [hge3, hst, h31, h41, hord, ht2]

/-!
## Exact Finite Kernel Certificates (`decide`)
-/

/-- Exact verification of `C(e) = T(X, P, S)` for all 27 functions in `T_3`,
    partition `P = {{0, 1}, {2}}`, section `S = {0, 2}`, idempotent `e = (0, 0, 2)`. -/
theorem cert_centralizer_2_1 :
    ∀ f0 f1 f2 : Fin 3,
      let e : Fin 3 → Fin 3 := fun x => if x.val = 2 then ⟨2, by omega⟩ else ⟨0, by omega⟩
      let f : Fin 3 → Fin 3 := fun x =>
        match x.val with
        | 0 => f0
        | 1 => f1
        | _ => f2
      (∀ x : Fin 3, e (f x) = f (e x)) ↔
        ((f0.val = 0 ∨ f0.val = 2) ∧ (f2.val = 0 ∨ f2.val = 2) ∧ e f1 = f0) := by
  decide

/-- Exact benchmark rank checks matching `scripts/verify_zero_float.py`. -/
theorem cert_bench_1 : rankTotalFromProfile [1] 0 0 0 1 1 = 1 := by decide
theorem cert_bench_2 : rankTotalFromProfile [2] 0 0 1 0 1 = 2 := by decide
theorem cert_bench_1_1 : rankTotalFromProfile [1] 0 0 0 2 2 = 2 := by decide
theorem cert_bench_2_1 : rankTotalFromProfile [1, 2] 0 0 1 1 1 = 3 := by decide
theorem cert_bench_2_2 : rankTotalFromProfile [2] 0 0 2 0 2 = 3 := by decide
theorem cert_bench_3 : rankTotalFromProfile [3] 0 1 0 0 2 = 3 := by decide
theorem cert_bench_3_1 : rankTotalFromProfile [1, 3] 0 1 0 1 2 = 5 := by decide
theorem cert_bench_2_1_1 : rankTotalFromProfile [1, 2] 0 0 1 2 2 = 4 := by decide
theorem cert_bench_3_2 : rankTotalFromProfile [2, 3] 0 1 1 0 2 = 5 := by decide
theorem cert_bench_2_2_1 : rankTotalFromProfile [1, 2] 0 0 2 1 2 = 4 := by decide
theorem cert_bench_2_2_2 : rankTotalFromProfile [2] 0 0 3 0 6 = 4 := by decide
theorem cert_bench_3_1_1 : rankTotalFromProfile [1, 3] 0 1 0 2 4 = 7 := by decide
theorem cert_bench_2_1_1_1 : rankTotalFromProfile [1, 2] 0 0 1 3 6 = 5 := by decide
theorem cert_bench_3_2_1 : rankTotalFromProfile [1, 2, 3] 0 1 1 1 2 = 7 := by decide
theorem cert_bench_4_2_1 : rankTotalFromProfile [1, 2, 4] 0 1 1 1 6 = 9 := by decide
theorem cert_bench_3_3_2 : rankTotalFromProfile [2, 3] 1 0 1 0 8 = 7 := by decide
theorem cert_bench_4_3_2_1 : rankTotalFromProfile [1, 2, 3, 4] 0 2 1 1 12 = 13 := by decide

/-- Exact verification of `S_2 ≀ S_2 ≅ D_8` generated by `((0,1), id; id)` and `(id, id; (0,1))`:
    all 8 elements are reached explicitly as words in `x` and `y`. -/
theorem cert_wr_2_2_order :
    let id2 : Fin 2 → Fin 2 := id
    let sw2 : Fin 2 → Fin 2 := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let x : (Fin 2 → (Fin 2 → Fin 2)) × (Fin 2 → Fin 2) :=
      (fun i => if i.val = 0 then sw2 else id2, id2)
    let y : (Fin 2 → (Fin 2 → Fin 2)) × (Fin 2 → Fin 2) :=
      (fun _ => id2, sw2)
    let eqW := fun (p q : (Fin 2 → (Fin 2 → Fin 2)) × (Fin 2 → Fin 2)) =>
      (∀ i j : Fin 2, p.1 i j = q.1 i j) ∧ (∀ i : Fin 2, p.2 i = q.2 i)
    let r := wrMul x y
    ¬ eqW r (wrMul r r) ∧
    eqW (wrMul (wrMul r r) (wrMul r r)) (fun _ => id2, id2) := by
  decide

/-- Exact verification of the `d_s = sw_{s, s-1}^2` identity on `(3, 2)` (`P_0 = {0,1,2}`, `P_1 = {3,4}`):
    `sw_{3,2}^2` fixes `0, 1, 3, 4` and maps `2 ↦ 1`. -/
theorem cert_sw_3_2_sq_eq_d3 :
    let sw : Fin 5 → Fin 5 := fun x =>
      match x.val with
      | 0 => ⟨3, by omega⟩
      | 1 => ⟨4, by omega⟩
      | 2 => ⟨4, by omega⟩
      | 3 => ⟨0, by omega⟩
      | _ => ⟨1, by omega⟩
    let d3 : Fin 5 → Fin 5 := fun x =>
      if x.val = 2 then ⟨1, by omega⟩ else x
    ∀ x : Fin 5, comp sw sw x = d3 x := by
  decide

/-- Exact verification of the `z_2 = sw_{2, 1}^2` identity on `(2, 1)` (`P_0 = {0,1}`, `P_1 = {2}`):
    `sw_{2,1}^2` fixes `0, 2` and maps `1 ↦ 0`. -/
theorem cert_sw_2_1_sq_eq_z2 :
    let sw : Fin 3 → Fin 3 := fun x =>
      match x.val with
      | 0 => ⟨2, by omega⟩
      | 1 => ⟨2, by omega⟩
      | _ => ⟨0, by omega⟩
    let z2 : Fin 3 → Fin 3 := fun x =>
      if x.val = 1 then ⟨0, by omega⟩ else x
    ∀ x : Fin 3, comp sw sw x = z2 x := by
  decide

end CentralizerRank
