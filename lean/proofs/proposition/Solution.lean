import Target

/- Binary symplectic space with a hyperbolic quadratic form. Each nonzero singular point has two physical copies. -/
abbrev BitF := ZMod 2
abbrev Vec3 := Fin 3 → BitF
abbrev Vec6 := Vec3 × Vec3
abbrev LabF := BitF × BitF

theorem bitCases (x : BitF) : x = 0 ∨ x = 1 := by revert x; decide
theorem twiceF (x : BitF) : x + x = 0 := by revert x; decide
theorem negF (x : BitF) : -x = x := by revert x; decide

def dF {I : Type} [Fintype I] (x y : I → BitF) : BitF := ∑ i, x i * y i
theorem dF_add {I : Type} [Fintype I] (x y z : I → BitF) :
    dF (x+y) z = dF x z + dF y z := by simp [dF, add_mul, Finset.sum_add_distrib]
theorem dF_right {I : Type} [Fintype I] (x y z : I → BitF) :
    dF x (y+z) = dF x y + dF x z := by simp [dF, mul_add, Finset.sum_add_distrib]
theorem dF_single {I : Type} [Fintype I] [DecidableEq I] (i : I) (a : BitF) (z : I → BitF) :
    dF (Pi.single i a) z = a * z i := by
  simp [dF, Pi.single_apply]
theorem dF_comm {I : Type} [Fintype I] (x y : I → BitF) : dF x y = dF y x := by
  simp [dF, mul_comm]

def quadF (x : Vec6) := dF x.1 x.2
def polarF (x y : Vec6) := dF x.1 y.2 + dF x.2 y.1
theorem pol_comm (x y : Vec6) : polarF x y = polarF y x := by
  rw [polarF, polarF, dF_comm x.1, dF_comm x.2, add_comm]
theorem pol_add (x y z : Vec6) : polarF (x+y) z = polarF x z + polarF y z := by
  simp only [polarF, Prod.fst_add, Prod.snd_add, dF_add]
  ac_rfl
theorem pol_right (x y z : Vec6) : polarF x (y+z) = polarF x y + polarF x z := by
  rw [pol_comm, pol_add, pol_comm y, pol_comm z]
theorem pol_zero (x : Vec6) : polarF 0 x = 0 := by simp [polarF, dF]
theorem pol_self (x : Vec6) : polarF x x = 0 := by
  rw [polarF, dF_comm, twiceF]
theorem quad_add (x y : Vec6) : quadF (x+y) = quadF x + quadF y + polarF x y := by
  simp only [quadF, Prod.fst_add, Prod.snd_add, dF_add, dF_right, polarF]
  rw [dF_comm y.1 x.2]
  ac_rfl
theorem twiceV (x : Vec6) : x + x = 0 := by
  ext <;> simp [twiceF]

def lfF (i : Fin 3) : Vec6 := (Pi.single i 1, 0)
def rtF (i : Fin 3) : Vec6 := (0, Pi.single i 1)
theorem pol_l (i : Fin 3) (x : Vec6) : polarF (lfF i) x = x.2 i := by
  simp [polarF, lfF, dF_single, show dF (0 : Vec3) x.1 = 0 by simp [dF]]
theorem pol_r (i : Fin 3) (x : Vec6) : polarF (rtF i) x = x.1 i := by
  simp [polarF, rtF, dF_single, show dF (0 : Vec3) x.2 = 0 by simp [dF]]
theorem pol_nonzero {x : Vec6} (h : x ≠ 0) : ∃ y, polarF x y = 1 := by
  by_contra! h'
  apply h
  apply Prod.ext
  · funext i
    simpa [pol_comm x, pol_r] using (bitCases _).resolve_right (h' (rtF i))
  · funext i
    simpa [pol_comm x, pol_l] using (bitCases _).resolve_right (h' (lfF i))

abbrev PointF := {p : Vec6 // quadF p = 0 ∧ p ≠ 0}
abbrev MainF := PointF × Bool
def lpoint (i : Fin 3) : PointF := ⟨lfF i, by simp [lfF, quadF, dF], by
  intro h
  simpa [lfF] using congrArg (fun (x : Vec6) => x.1 i) h⟩
def rpoint (i : Fin 3) : PointF := ⟨rtF i, by simp [rtF, quadF, dF], by
  intro h
  simpa [rtF] using congrArg (fun (x : Vec6) => x.2 i) h⟩

def encF (x : Vec6) (j : MainF) := polarF j.1.val x
theorem enc_add (x y : Vec6) : encF (x+y) = encF x + encF y := by
  funext j; exact pol_right _ _ _
theorem enc_zero : encF 0 = 0 := by
  funext j; exact (pol_comm _ _).trans (pol_zero _)
def readF (z : MainF → BitF) : Vec6 :=
  (fun i => z (rpoint i, false), fun i => z (lpoint i, false))
theorem read_enc (x : Vec6) : readF (encF x) = x := by
  apply Prod.ext <;> funext i <;> simp [readF, encF, lpoint, rpoint, pol_l, pol_r]

def liftF (x : Vec6) : MainF → BitF :=
  ∑ i : Fin 3, (Pi.single (lpoint i, false) (x.1 i) +
                  Pi.single (rpoint i, false) (x.2 i))
theorem lift_dot (x : Vec6) (z : MainF → BitF) :
    dF (liftF x) z = polarF x (readF z) := by
  unfold liftF
  have h (f : Fin 3 → MainF → BitF) :
      dF (∑ i, f i) z = ∑ i, dF (f i) z := by simp [Fin.sum_univ_succ, dF_add]
  rw [h]
  simp only [dF_add, dF_single, Finset.sum_add_distrib]
  rfl

def signF (x : BitF) : ℂ := if x = 0 then 1 else -1
theorem sign_add (x y : BitF) : signF (x+y) = signF x * signF y := by
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    simp [signF, twiceF]
theorem sign_sq (x : BitF) : signF x * signF x = 1 := by
  rw [← sign_add, twiceF]; rfl
theorem sign_sumF {I : Type} [Fintype I] (f : I → BitF) :
    signF (∑ i, f i) = ∏ i, signF (f i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp [signF]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sign_add, ih]

/- Character sums give the phase of an eighth root of unity on one copy of the quadric. -/
theorem dotSumF (x : Vec3) :
    (∑ y : Vec3, signF (dF x y)) = if x = 0 then 8 else 0 := by
  split_ifs with h
  · subst x
    simp [dF, signF, Vec3, BitF, ZMod.card]
  have h' : ∃ i, x i = 1 := by
    by_contra! h'
    exact h (funext fun i => (bitCases _).resolve_right (h' i))
  obtain ⟨i, hi⟩ := h'
  have e := Equiv.sum_comp (Equiv.addLeft (Pi.single i (1 : BitF) : Vec3))
    (fun y => signF (dF x y))
  have hx : signF (dF x (Pi.single i 1)) = -1 := by
    rw [dF_comm, dF_single, hi, one_mul]; simp [signF]
  simp only [Equiv.coe_addLeft, dF_right, sign_add, hx, neg_one_mul, Finset.sum_neg_distrib] at e
  linear_combination -e / 2

theorem gaussF : (∑ y : Vec6, signF (quadF y)) = 8 := by
  rw [Fintype.sum_prod_type]
  simp only [quadF, dotSumF]
  simp

theorem gaussShiftF (x : Vec6) :
    (∑ p : Vec6, signF (quadF p) * signF (polarF p x)) = 8 * signF (quadF x) := by
  rw [← gaussF, ← Equiv.sum_comp (Equiv.addRight x) (fun y : Vec6 => signF (quadF y)),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Equiv.coe_addRight, quad_add, sign_add]
  conv_rhs => rw [mul_right_comm, mul_assoc (signF (quadF p)) (signF (quadF x)) (signF (quadF x)), sign_sq, mul_one]

theorem polSumF (x : Vec6) (hx : x ≠ 0) :
    (∑ p : Vec6, signF (polarF p x)) = 0 := by
  obtain ⟨y, hy⟩ := pol_nonzero hx
  have e := Equiv.sum_comp (Equiv.addRight y) (fun p => signF (polarF p x))
  have h : signF (polarF y x) = -1 := by rw [pol_comm, hy]; simp [signF]
  simp only [Equiv.coe_addRight, pol_add, sign_add, h, mul_neg_one, Finset.sum_neg_distrib] at e
  linear_combination -e / 2

def hitsF (x : Vec6) : ℕ := ∑ p : PointF, (polarF p.val x).val

theorem hitCountF (x : Vec6) (hx : x ≠ 0) :
    (hitsF x : ℂ) * 4 = 72 - 8 * signF (quadF x) := by
  let test := fun p : Vec6 => quadF p = 0 ∧ p ≠ 0
  have he (p : Vec6) :
      (if test p then ((polarF p x).val : ℂ) else 0) * 4 =
      1 - signF (polarF p x) + signF (quadF p) - signF (quadF p) * signF (polarF p x) := by
    by_cases hz : p = 0
    · subst p; simp [test, pol_zero, signF]
    rcases bitCases (quadF p) with h | h <;>
      rcases bitCases (polarF p x) with g | g <;> simp [test, h, g, hz, signF, show (1 : BitF).val = 1 from rfl]
    ring
  have hc : Fintype.card Vec6 = 64 := by
    simp [Vec6, Vec3, BitF, ZMod.card]
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => he p)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, polSumF _ hx, gaussF, gaussShiftF, Finset.sum_const,
    Finset.card_univ, hc, nsmul_eq_mul] at e
  unfold hitsF PointF
  push_cast
  rw [← Fintype.sum_subtype_add_sum_subtype test (fun i => if test i then ((polarF i x).val : ℂ) else 0)] at e
  simp only [show ∀ p : {p // test p}, test p.val from fun p => p.property,
    show ∀ p : {p // ¬test p}, ¬test p.val from fun p => p.property,
    ite_true, ite_false, Finset.sum_const_zero, add_zero] at e
  norm_num at e
  exact e

theorem arithF (n : ℕ) (a : BitF) (w : ℂ) (hw : w ^ 4 = -1)
    (e : (n : ℂ) * 4 = 72 - 8 * signF a) : w ^ n = signF a := by
  rcases bitCases a with g | g
  · have c : (n : ℂ) = 16 := by
      norm_num [g, signF] at e
      linear_combination e / 4
    have d : n = 16 := by exact_mod_cast c
    rw [d, show 16 = 4 * 4 from rfl, pow_mul, hw, g]; norm_num [signF]
  · have c : (n : ℂ) = 20 := by
      norm_num [g, signF] at e
      linear_combination e / 4
    have d : n = 20 := by exact_mod_cast c
    rw [d, show 20 = 4 * 5 from rfl, pow_mul, hw, g]; norm_num [signF]

theorem phaseCountF (w : ℂ) (hw : w ^ 4 = -1) (x : Vec6) :
    w ^ hitsF x = signF (quadF x) := by
  by_cases h : x = 0
  · subst x
    simp [hitsF, show ∀ p, polarF p 0 = 0 from fun p => (pol_comm p 0).trans (pol_zero p),
      signF, quadF, dF]
  exact arithF _ _ w hw (hitCountF x h)

variable {n : ℕ}

/- The two flags have equal weight on every pair of bits. Their coordinate images have different dimensions. The parameter t names the twisted block. -/
abbrev MarkF := Fin 3 × Fin 3
abbrev SiteF := Bool × (MainF ⊕ MarkF)
abbrev MsgF := Bool → Vec6 × (MainF → BitF)
abbrev DataF := Bool → Vec6

def flagF (b : Bool) (a c : BitF) (j : Fin 3) : LabF :=
  if b then (if j = 2 then 0 else (a,c))
  else (if j = 0 then a else if j = 1 then c else a+c, 0)

theorem flag_add (b : Bool) (a c d f : BitF) (j : Fin 3) :
    flagF b (a+d) (c+f) j = flagF b a c j + flagF b d f j := by
  cases b <;> fin_cases j <;> apply Prod.ext <;> norm_num [flagF]
  ring

theorem flag_dot (b : Bool) (a c d f : BitF) :
    ∑ j, (flagF b a c j).2 * (flagF b d f j).1 = 0 := by
  cases b <;> norm_num [flagF, Fin.sum_univ_succ, twiceF]

def countF (u : LabF) : ℕ := if u = 0 then 0 else 1
theorem flag_wt (b : Bool) (a c : BitF) :
    ∑ j, countF (flagF b a c j) = ∑ j, countF (flagF false a c j) := by
  rcases bitCases a with rfl | rfl <;> rcases bitCases c with rfl | rfl <;>
    cases b <;> decide

def validF (t : Bool) (m : MsgF) : Prop :=
  ∀ b y, dF (m b).2 (encF y) = if b = t then polarF (m b).1 y else 0
def dataF (m : MsgF) : DataF := fun b => (m b).1
def canonF (t : Bool) (u : DataF) : MsgF :=
  fun b => (u b, if b = t then liftF (u b) else 0)

theorem canon_ok (t : Bool) (u : DataF) : validF t (canonF t u) := by
  intro b y
  by_cases h : b = t
  · simp [canonF, h, lift_dot, read_enc]
  · simp [canonF, h, dF]
theorem valid_zero (t : Bool) : validF t 0 := by
  intro b y; simp [pol_zero, dF]
theorem valid_add {t : Bool} {m n : MsgF} (hm : validF t m) (hn : validF t n) :
    validF t (m+n) := by
  intro b y
  simp only [Pi.add_apply, Prod.snd_add, Prod.fst_add, dF_add, pol_add, hm b y, hn b y]
  split <;> simp

def letterF (m : MsgF) (i : SiteF) : LabF :=
  match i.2 with
  | .inl p => (encF (m i.1).1 p, (m i.1).2 p)
  | .inr j => flagF i.1 ((m i.1).1.1 j.1) ((m i.1).1.2 j.1) j.2


def wordF (e : SiteF ≃ Fin n) (m : MsgF) (i : Fin n) := letterF m (e.symm i)
theorem word_at (e : SiteF ≃ Fin n) (m : MsgF) (i : SiteF) :
    wordF e m (e i) = letterF m i := by simp [wordF]
theorem word_add (e : SiteF ≃ Fin n) (m z : MsgF) :
    wordF e (m+z) = wordF e m + wordF e z := by
  funext i
  obtain ⟨⟨b, p|j⟩, rfl⟩ := e.surjective i
  · simp [word_at, letterF, enc_add, Prod.mk_add_mk]
  · simp [word_at, letterF, flag_add]
theorem word_zero (e : SiteF ≃ Fin n) : wordF e 0 = 0 := by
  have h := word_add e 0 0
  rw [zero_add] at h
  exact (add_left_cancel (a := wordF e 0) (h.symm.trans (add_zero _).symm))
theorem word_inj (e : SiteF ≃ Fin n) : Function.Injective (wordF e) := by
  intro m z he
  funext b
  have h (p : MainF) : (encF (m b).1 p, (m b).2 p) = (encF (z b).1 p, (z b).2 p) := by
    simpa only [word_at, letterF] using congrFun he (e (b, .inl p))
  apply Prod.ext
  · simpa only [read_enc] using congrArg readF (funext fun p => congrArg Prod.fst (h p))
  · exact funext fun p => congrArg Prod.snd (h p)

def codeF (e : SiteF ≃ Fin n) (t : Bool) : AddSubgroup (Fin n → LabF) where
  carrier := {w | ∃ m, validF t m ∧ wordF e m = w}
  zero_mem' := ⟨0, valid_zero t, word_zero e⟩
  add_mem' := by
    rintro _ _ ⟨m,h,rfl⟩ ⟨z,g,rfl⟩
    exact ⟨m+z, valid_add h g, word_add e _ _⟩
  neg_mem' := by
    intro w hw
    have h : -w = w := by ext <;> simp
    rwa [h]

noncomputable def msgF {e : SiteF ≃ Fin n} {t : Bool} (c : codeF e t) : MsgF :=
  Classical.choose (show ∃ m, validF t m ∧ wordF e m = c.val from c.property)
theorem msg_ok {e : SiteF ≃ Fin n} {t : Bool} (c : codeF e t) :
    validF t (msgF c) ∧ wordF e (msgF c) = c.val :=
  Classical.choose_spec (show ∃ m, validF t m ∧ wordF e m = c.val from c.property)

def flipF (m : MsgF) : MsgF := fun b => m (!b)
theorem flip_ok {m : MsgF} {t : Bool} (h : validF t m) : validF (!t) (flipF m) := by
  intro b y
  have e := h (!b) y
  cases t <;> cases b <;> simpa [flipF] using e

theorem msg_word (e : SiteF ≃ Fin n) {t : Bool} {m : MsgF} (h : validF t m) :
    msgF (⟨wordF e m, m, h, rfl⟩ : codeF e t) = m := word_inj e (msg_ok _).2

noncomputable def isoF (e : SiteF ≃ Fin n) : codeF e true ≃+ codeF e false where
  toFun c := ⟨wordF e (flipF (msgF c)), _, flip_ok (msg_ok c).1, rfl⟩
  invFun c := ⟨wordF e (flipF (msgF c)), _, flip_ok (msg_ok c).1, rfl⟩
  left_inv c := by
    apply Subtype.ext
    change wordF e (flipF (msgF (⟨_, _, flip_ok (msg_ok c).1, rfl⟩ : codeF e false))) = c.val
    rw [msg_word e (flip_ok (msg_ok c).1)]
    have hf : flipF (flipF (msgF c)) = msgF c := by funext b; simp [flipF]
    rw [hf, (msg_ok c).2]
  right_inv c := by
    apply Subtype.ext
    change wordF e (flipF (msgF (⟨_, _, flip_ok (msg_ok c).1, rfl⟩ : codeF e true))) = c.val
    rw [msg_word e (flip_ok (msg_ok c).1)]
    have hf : flipF (flipF (msgF c)) = msgF c := by funext b; simp [flipF]
    rw [hf, (msg_ok c).2]
  map_add' c d := by
    apply Subtype.ext
    change wordF e (flipF (msgF (c+d))) = wordF e (flipF (msgF c)) + wordF e (flipF (msgF d))
    have h : msgF (c+d) = msgF c + msgF d := by
      apply word_inj e
      rw [word_add, (msg_ok _).2, (msg_ok _).2, (msg_ok _).2]; rfl
    rw [h, ← word_add]
    rfl

def weightF (w : Fin n → LabF) := (Finset.univ.filter fun i => w i ≠ 0).card
theorem wt_sum (w : Fin n → LabF) : weightF w = ∑ i, countF (w i) := by
  unfold weightF
  have h := Finset.sum_boole (s := Finset.univ) (R := ℕ) (fun i => w i ≠ 0)
  simpa [ite_not, countF] using h.symm

theorem wt_word (e : SiteF ≃ Fin n) (m : MsgF) :
    weightF (wordF e m) = ∑ b : Bool,
      ((∑ p, countF (encF (m b).1 p, (m b).2 p)) +
       ∑ i, ∑ j, countF (flagF false ((m b).1.1 i) ((m b).1.2 i) j)) := by
  rw [wt_sum, ← e.sum_comp (fun i => countF (wordF e m i)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type (α₁ := Fin 3) (α₂ := Fin 3)]
  simp only [word_at, letterF, flag_wt]

theorem iso_wt (e : SiteF ≃ Fin n) (c : codeF e true) :
    weightF (isoF e c).val = weightF c.val := by
  change weightF (wordF e (flipF (msgF c))) = _
  rw [← (msg_ok c).2, wt_word, wt_word, Fintype.sum_bool, Fintype.sum_bool]
  exact add_comm _ _

def xF (w : Fin n → LabF) : Fin n → BitF := fun i => (w i).1
def zF (w : Fin n → LabF) : Fin n → BitF := fun i => (w i).2

theorem word_pair (e : SiteF ≃ Fin n) (t : Bool) (m r : MsgF) (h : validF t m) :
    dF (zF (wordF e m)) (xF (wordF e r)) = polarF (m t).1 (r t).1 := by
  unfold dF
  rw [← e.sum_comp (fun i => zF (wordF e m) i * xF (wordF e r) i), Fintype.sum_prod_type]
  have hb (b : Bool) : (∑ i : MainF ⊕ MarkF, zF (wordF e m) (e (b,i)) *
      xF (wordF e r) (e (b,i))) = if b = t then polarF (m b).1 (r b).1 else 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type (α₁ := Fin 3) (α₂ := Fin 3)]
    simp only [zF, xF, word_at, letterF, flag_dot, Finset.sum_const_zero, add_zero]
    exact h b _
  simp [hb]

theorem orthF (e : SiteF ≃ Fin n) (t : Bool) (c d : codeF e t) :
    (∑ i, ((c.val i).1 * (d.val i).2 - (d.val i).1 * (c.val i).2)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  change dF (xF c.val) (zF d.val) = dF (xF d.val) (zF c.val)
  rw [dF_comm, dF_comm (xF d.val), ← (msg_ok c).2, ← (msg_ok d).2,
    word_pair e t _ _ (msg_ok d).1, word_pair e t _ _ (msg_ok c).1, pol_comm]

/- A monomial map would preserve vanishing on all coordinates with proper image. Reading the first flag then forces a family of lifts in coordinate lines. Summing on three hyperbolic pairs rules this out. -/
def monoMapF (π : Equiv.Perm (Fin n)) (τ : Fin n → LabF ≃+ LabF)
    (w : Fin n → LabF) (i : Fin n) := τ i (w (π.symm i))

def carriesF (e : SiteF ≃ Fin n) (π : Equiv.Perm (Fin n)) (τ : Fin n → LabF ≃+ LabF) :=
  (monoMapF π τ) '' (codeF e true : Set (Fin n → LabF)) =
    (codeF e false : Set (Fin n → LabF))

theorem twinF (j : MainF) :
    ∃ z : MainF → BitF, z j = 1 ∧ ∀ y, dF z (encF y) = 0 := by
  let k : MainF := (j.1, !j.2)
  have hk : j ≠ k := by intro h; simpa [k] using congrArg Prod.snd h
  refine ⟨Pi.single j 1 + Pi.single k 1, by simp [hk], fun y => ?_⟩
  rw [dF_add, dF_single, dF_single, one_mul, one_mul]
  exact twiceF _

theorem full_mainF (e : SiteF ≃ Fin n) (b : Bool) (j : MainF) (a : LabF) :
    ∃ m, validF true m ∧ wordF e m (e (b, .inl j)) = a := by
  obtain ⟨y,hy⟩ := pol_nonzero j.1.property.2
  obtain ⟨z,hz,ho⟩ := twinF j
  let u := fun _ : Bool => if a.1 = 0 then (0 : Vec6) else y
  have hu : encF (u b) j = a.1 := by
    rcases bitCases a.1 with h|h
    · simp [u,h,enc_zero]
    · simp [u,h,encF,hy]
  let m := canonF true u
  by_cases h : (m b).2 j = a.2
  · refine ⟨m, canon_ok _ _, ?_⟩
    rw [word_at]
    exact Prod.ext hu h
  let r : MsgF := fun _ => (0,z)
  have hr : validF true r := by intro c x; simp [r, ho, pol_zero]
  refine ⟨m+r, valid_add (canon_ok _ _) hr, ?_⟩
  rw [word_at]
  apply Prod.ext
  · change encF (u b + 0) j = _
    rwa [add_zero]
  · change (m b).2 j + z j = a.2
    rw [hz]
    rcases bitCases ((m b).2 j) with hm|hm <;>
      rcases bitCases a.2 with ha|ha <;> simp_all only [zero_add, twiceF, not_true_eq_false]

theorem thinF (e : SiteF ≃ Fin n) (i : Fin n)
    (h : ¬ ∀ a : LabF, ∃ m, validF true m ∧ wordF e m i = a)
    (m : MsgF) (hm : (m false).1 = 0) : wordF e m i = 0 := by
  obtain ⟨⟨b, j|⟨k,l⟩⟩, rfl⟩ := e.surjective i
  · exact (h (full_mainF e b j)).elim
  rw [word_at]
  cases b
  · simp [letterF, flagF, hm]
  by_cases hl : l = 2
  · simp [letterF, flagF, hl]
  apply False.elim
  apply h
  intro a
  let u : DataF := fun _ => (fun _ => a.1, fun _ => a.2)
  refine ⟨canonF true u, canon_ok _ _, ?_⟩
  simp [word_at, letterF, flagF, hl, canonF, u]

theorem sendsF {e : SiteF ≃ Fin n} {π : Equiv.Perm (Fin n)} {τ : Fin n → LabF ≃+ LabF}
    (h : carriesF e π τ) (m : MsgF) (hm : validF true m) :
    ∃ r, validF false r ∧ wordF e r = monoMapF π τ (wordF e m) := by
  have hmem : monoMapF π τ (wordF e m) ∈ (codeF e false : Set (Fin n → LabF)) := by
    rw [← show (monoMapF π τ) '' _ = _ from h]
    exact ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  exact hmem

theorem markF {e : SiteF ≃ Fin n} {π : Equiv.Perm (Fin n)} {τ : Fin n → LabF ≃+ LabF}
    (h : carriesF e π τ) (m : MsgF) (hm : (m false).1 = 0) (i : MarkF) :
    monoMapF π τ (wordF e m) (e (false, .inr i)) = 0 := by
  let j := e (false, .inr i)
  suffices hs : ¬ ∀ a : LabF, ∃ r, validF true r ∧ wordF e r (π.symm j) = a by
    exact (congrArg (τ j) (thinF e _ hs m hm)).trans (map_zero _)
  intro hall
  obtain ⟨r, hr, he⟩ := hall ((τ j).symm (0,1))
  obtain ⟨s, _, hs⟩ := sendsF h r hr
  have g : wordF e s j = (0,1) := by rw [hs, monoMapF, he, AddEquiv.apply_symm_apply]
  have f := congrArg Prod.snd g
  simp [j, word_at, letterF, flagF] at f

def bareF (x : Vec6) : MsgF := fun b => (if b then 0 else x, 0)
theorem bare_ok (x : Vec6) : validF true (bareF x) := by
  intro b y; cases b <;> simp [bareF, pol_zero, dF]

theorem bare_z (e : SiteF ≃ Fin n) (x : Vec6) (i : Fin n) : (wordF e (bareF x) i).2 = 0 := by
  obtain ⟨⟨b,p|j⟩, rfl⟩ := e.surjective i
  · rw [word_at]; rfl
  cases b <;> simp [word_at, letterF, flagF, bareF, apply_ite Prod.snd]

theorem bare_surj {e : SiteF ≃ Fin n} {π : Equiv.Perm (Fin n)} {τ : Fin n → LabF ≃+ LabF}
    (h : carriesF e π τ) (x : Vec6) :
    ∃ (r : MsgF) (y : Vec6), validF false r ∧ (r false).1 = x ∧
      wordF e r = monoMapF π τ (wordF e (bareF y)) := by
  let s := canonF false (fun _ => x)
  have hmem : wordF e s ∈ (monoMapF π τ) '' (codeF e true : Set (Fin n → LabF)) := by
    rw [show (monoMapF π τ) '' _ = _ from h]
    exact ⟨s, canon_ok _ _, rfl⟩
  obtain ⟨_, ⟨m,_,rfl⟩,he⟩ := hmem
  let y := (m false).1
  obtain ⟨r,hr,her⟩ := sendsF h (bareF y) (bare_ok _)
  refine ⟨r,y,hr,?_,her⟩
  have aux (j : MarkF) : wordF e r (e (false, .inr j)) = wordF e s (e (false, .inr j)) := by
    have hh : ((m + bareF y) false).1 = 0 := twiceV _
    have g := markF h _ hh j
    rw [word_add] at g
    let i := e (false, Sum.inr (α := MainF) j)
    rw [her, ← he]
    change τ i (_ + _) = 0 at g
    rw [map_add, add_eq_zero_iff_neg_eq] at g
    have neg (a : LabF) : -a = a := by ext <;> simp
    exact (g.symm.trans (neg _))
  apply Prod.ext <;> funext i
  · simpa [word_at, letterF, flagF, s, canonF] using congrArg Prod.fst (aux (i,0))
  · simpa [word_at, letterF, flagF, s, canonF] using congrArg Prod.fst (aux (i,1))

theorem collinearF (τ : LabF ≃+ LabF) (a b : LabF) (ha : a.2 = 0) (hb : b.2 = 0) :
    (τ a).2 * (τ b).1 = (τ b).2 * (τ a).1 := by
  obtain ⟨a, c⟩ := a
  obtain ⟨b, d⟩ := b
  change c = 0 at ha
  change d = 0 at hb
  subst c d
  have g : ((0,0) : LabF) = 0 := rfl
  rcases bitCases a with rfl|rfl <;> rcases bitCases b with rfl|rfl <;> simp [g]

theorem no_diagF (s : MainF → BitF)
    (h : ∀ x y : Vec6, dF (fun j => s j * encF x j) (encF y) = polarF x y) : False := by
  have g (i : Fin 3) : polarF (lfF i) (rtF i) = 1 := by simp [pol_l, rtF]
  have f (j : MainF) :
      ∑ i, s j * encF (lfF i) j * encF (rtF i) j = 0 := by
    have hx (i : Fin 3) : encF (lfF i) j = j.1.val.2 i := by rw [encF, pol_comm, pol_l]
    have hy (i : Fin 3) : encF (rtF i) j = j.1.val.1 i := by rw [encF, pol_comm, pol_r]
    simp only [hx, hy, mul_assoc, ← Finset.mul_sum]
    change s j * dF j.1.val.2 j.1.val.1 = 0
    rw [dF_comm, show dF j.1.val.1 j.1.val.2 = 0 from j.1.property.1, mul_zero]
  have e : (∑ i, dF (fun j => s j * encF (lfF i) j) (encF (rtF i))) = 0 := by
    unfold dF
    rw [Finset.sum_comm]
    simp only [f, Finset.sum_const_zero]
  simp only [h, g, Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty, twiceF, add_zero, one_ne_zero] at e

theorem no_monoF (e : SiteF ≃ Fin n) (π : Equiv.Perm (Fin n)) (τ : Fin n → LabF ≃+ LabF)
    (h : carriesF e π τ) : False := by
  choose r y hr hx he using bare_surj h
  have g (x z : Vec6) (j : MainF) :
      (r x false).2 j * encF z j = (r z false).2 j * encF x j := by
    let i := e (false, Sum.inl (β := MarkF) j)
    have l := collinearF (τ i) _ _ (bare_z e (y x) (π.symm i)) (bare_z e (y z) (π.symm i))
    have eq (a : Vec6) : τ i (wordF e (bareF (y a)) (π.symm i)) = (encF a j, (r a false).2 j) := by
      change monoMapF π τ _ i = _
      rw [← he]
      simp [i, word_at, letterF, hx]
    rw [eq, eq] at l
    exact l
  choose w hw using fun j : MainF => pol_nonzero j.1.property.2
  apply no_diagF (fun j => (r (w j) false).2 j)
  intro a b
  have eq : (fun j => (r (w j) false).2 j * encF a j) = (r a false).2 := by
    funext j
    rw [g, show encF (w j) j = 1 from hw j, mul_one]
  rw [eq, hr a false b, ite_eq_left rfl, hx]

/- Translate the signed Pauli equations into amplitude equations with the specified positive Y convention. -/
abbrev BitsF (n : ℕ) := Fin n → BitF
abbrev StateF (n : ℕ) := BitsF n → ℂ
abbrev MatF := Matrix (Fin 2) (Fin 2) ℂ

def pF (a : LabF) : MatF := Matrix.of fun (x y : Fin 2) =>
  if x.val = (y.val + ZMod.val a.1) % 2 then
    Complex.I ^ (ZMod.val a.1 * ZMod.val a.2) * (-1 : ℂ) ^ (ZMod.val a.2 * y.val)
  else 0

def tensF (M : Fin n → MatF) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)
def opF (w : Fin n → LabF) := tensF (fun i => pF (w i))
def imagF (a : LabF) := Complex.I ^ (a.1.val * a.2.val)
def phaseF (w : Fin n → LabF) := ∏ i, imagF (w i)

theorem imag_sqF (a : LabF) : imagF a * imagF a = signF (a.2 * a.1) := by
  obtain ⟨a,b⟩ := a
  rcases bitCases a with rfl|rfl <;> rcases bitCases b with rfl|rfl <;>
    simp [imagF, signF, show (1 : BitF).val = 1 from rfl, Complex.I_mul_I]

theorem phase_sqF (e : SiteF ≃ Fin n) (t : Bool) (c : codeF e t) :
    phaseF c.val * phaseF c.val = 1 := by
  unfold phaseF
  rw [← Finset.prod_mul_distrib]
  simp only [imag_sqF, ← sign_sumF]
  change signF (dF (zF c.val) (xF c.val)) = 1
  rw [← (msg_ok c).2, word_pair e t _ _ (msg_ok c).1, pol_self]
  rfl

theorem pF_at (a : LabF) (x y : BitF) :
    pF a x y = if x = y + a.1 then imagF a * signF (a.2 * y) else 0 := by
  have h : (x.val = (y.val + a.1.val) % 2) ↔ x = y + a.1 := by
    rw [← ZMod.val_add]; exact ZMod.val_injective _ |>.eq_iff
  have g : (-1 : ℂ) ^ (a.2.val * y.val) = signF (a.2 * y) := by
    rcases bitCases a.2 with f|f <;> rcases bitCases y with rfl|rfl <;>
      simp [f, signF, show (1 : BitF).val = 1 from rfl]
  change (if x.val = (y.val + a.1.val) % 2 then imagF a * (-1 : ℂ) ^ (a.2.val * y.val) else 0) = _
  simp only [g,h]

theorem op_entryF (w : Fin n → LabF) (x y : BitsF n) :
    opF w x y = if x = y + xF w then phaseF w * signF (dF (zF w) y) else 0 := by
  change (∏ i, pF (w i) (x i) (y i)) = _
  split_ifs with h
  · subst x
    simp only [Pi.add_apply, xF, pF_at, ite_true, Finset.prod_mul_distrib, dF, sign_sumF]
    rfl
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change x i ≠ y i + (w i).1 at hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [pF_at, ite_eq_right hi])

theorem translateF (w : Fin n → LabF) (ψ : StateF n) (y : BitsF n) :
    Matrix.mulVec (opF w) ψ (y + xF w) = phaseF w * signF (dF (zF w) y) * ψ y := by
  change (∑ v : BitsF n, opF w (y + xF w) v * ψ v) = _
  simp only [op_entryF, add_left_inj, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

noncomputable def negTagF {e : SiteF ≃ Fin n} {t : Bool} (c : codeF e t) : Bool :=
  open scoped Classical in decide (phaseF c.val * signF (quadF (msgF c t).1) ≠ 1)

theorem tag_valF {e : SiteF ≃ Fin n} {t : Bool} (c : codeF e t) :
    (if negTagF c then (-1 : ℂ) else 1) = phaseF c.val * signF (quadF (msgF c t).1) := by
  let a := phaseF c.val * signF (quadF (msgF c t).1)
  have h : a * a = 1 := by
    unfold a
    rw [mul_mul_mul_comm, phase_sqF, sign_sq, one_mul]
  have h' : a = 1 ∨ a = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [sq, h, one_pow]
  unfold negTagF
  change (if decide (a ≠ 1) then (-1 : ℂ) else 1) = a
  rcases h' with g|g <;> norm_num [g]

def spaceF (e : SiteF ≃ Fin n) (t : Bool) : Set (StateF n) :=
  {ψ | ∀ c : codeF e t, Matrix.mulVec (opF c.val) ψ =
    (if negTagF c then (-1 : ℂ) else 1) • ψ}

def ruleF (e : SiteF ≃ Fin n) (t : Bool) (ψ : StateF n) : Prop :=
  ∀ m, validF t m → ∀ y, ψ (y + xF (wordF e m)) =
    signF (quadF (m t).1 + dF (zF (wordF e m)) y) * ψ y

theorem phase_cancelF (a : ℂ) (h : a * a = 1) (b c : BitF) (u v : ℂ) :
    a * signF c * u = a * signF b * v ↔ v = signF (b+c) * u := by
  rw [sign_add]
  have ha : a ≠ 0 := by intro e; simp [e] at h
  rw [mul_assoc, mul_assoc a, mul_right_inj' ha]
  constructor
  · intro he
    rw [mul_assoc, he, ← mul_assoc, sign_sq, one_mul]
  · intro he
    rw [he, mul_assoc (signF b) (signF c), ← mul_assoc, sign_sq, one_mul]

theorem space_iffF (e : SiteF ≃ Fin n) (t : Bool) (ψ : StateF n) :
    ψ ∈ spaceF e t ↔ ruleF e t ψ := by
  have hh (c : codeF e t) (y : BitsF n) :
      Matrix.mulVec (opF c.val) ψ (y + xF c.val) =
        ((if negTagF c then (-1 : ℂ) else 1) • ψ) (y + xF c.val) ↔
      ψ (y + xF c.val) = signF (quadF (msgF c t).1 + dF (zF c.val) y) * ψ y := by
    rw [translateF, tag_valF, Pi.smul_apply, smul_eq_mul, phase_cancelF _ (phase_sqF e t c)]
  constructor
  · intro h m hm y
    let c : codeF e t := ⟨_, m, hm, rfl⟩
    have g := (hh c y).mp (congrFun (h c) _)
    rw [show msgF c = m from msg_word e hm] at g
    exact g
  · intro h c
    funext x
    obtain ⟨y,rfl⟩ := (Equiv.addRight (xF c.val)).surjective x
    apply (hh c y).mpr
    simpa only [(msg_ok c).2] using h (msgF c) (msg_ok c).1 y

/- The shift orbit supplies a nonzero state. Pure Z checks force the main part of every occupied basis vector to lie in the evaluation code. -/
def partF (e : SiteF ≃ Fin n) (y : BitsF n) (b : Bool) : MainF → BitF :=
  fun p => y (e (b, .inl p))
def decodeF (e : SiteF ≃ Fin n) (y : BitsF n) : DataF :=
  fun b => readF (partF e y b)

theorem part_wordF (e : SiteF ≃ Fin n) (m : MsgF) (b : Bool) :
    partF e (xF (wordF e m)) b = encF (m b).1 := by
  funext p; simp [partF, xF, word_at, letterF]

theorem decode_addF (e : SiteF ≃ Fin n) (y : BitsF n) (m : MsgF) (b : Bool) :
    decodeF e (y + xF (wordF e m)) b = decodeF e y b + (m b).1 := by
  have he : partF e (y + xF (wordF e m)) b = partF e y b + encF (m b).1 := by
    rw [← part_wordF e m b]; rfl
  unfold decodeF
  rw [he]
  have hr (x z : MainF → BitF) : readF (x+z) = readF x + readF z := rfl
  rw [hr, read_enc]

theorem x_sameF (e : SiteF ≃ Fin n) {m r : MsgF} (h : ∀ b, (m b).1 = (r b).1) :
    xF (wordF e m) = xF (wordF e r) := by
  funext i
  obtain ⟨⟨b,p|j⟩,rfl⟩ := e.surjective i <;> simp [xF, word_at, letterF, h]

def orbitF (e : SiteF ≃ Fin n) (y : BitsF n) : Prop :=
  ∃ m, xF (wordF e m) = y
theorem orbit_shiftF (e : SiteF ≃ Fin n) (y : BitsF n) (m : MsgF) :
    orbitF e (y + xF (wordF e m)) ↔ orbitF e y := by
  have add (r : MsgF) : xF (wordF e (r+m)) = xF (wordF e r) + xF (wordF e m) := by
    rw [word_add]; rfl
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨r+m, ?_⟩
    rw [add, hr, add_assoc]
    have h (z : BitsF n) : z + z = 0 := by funext i; exact twiceF _
    rw [h, add_zero]
  · rintro ⟨r,rfl⟩
    exact ⟨r+m, add r⟩

noncomputable def stateF (e : SiteF ≃ Fin n) (t : Bool) : StateF n :=
  open scoped Classical in fun y => if orbitF e y then signF (quadF (decodeF e y t)) else 0

theorem state_inF (e : SiteF ≃ Fin n) (t : Bool) : stateF e t ∈ spaceF e t := by
  apply (space_iffF e t _).mpr
  intro m hm y
  unfold stateF
  rw [orbit_shiftF]
  split_ifs with h
  · obtain ⟨r,rfl⟩ := h
    rw [decode_addF, word_pair e t m r hm]
    have hd : decodeF e (xF (wordF e r)) t = (r t).1 := by rw [decodeF,part_wordF,read_enc]
    rw [hd, quad_add, pol_comm, ← sign_add]
    congr 1
    ac_rfl
  · rw [mul_zero]

theorem state_neF (e : SiteF ≃ Fin n) (t : Bool) : stateF e t ≠ 0 := by
  have h : orbitF e 0 := ⟨0, by rw [word_zero]; rfl⟩
  intro g
  have f := congrFun g 0
  simp only [stateF, h, ite_true, Pi.zero_apply] at f
  have j := sign_sq (quadF (decodeF e 0 t))
  simp [f] at j

def checkMsgF (b : Bool) (z : MainF → BitF) : MsgF := fun c => (0, if c = b then z else 0)

theorem check_dotF (e : SiteF ≃ Fin n) (b : Bool) (z : MainF → BitF) (y : BitsF n) :
    dF (zF (wordF e (checkMsgF b z))) y = dF z (partF e y b) := by
  let w := wordF e (checkMsgF b z)
  have he (a : Bool) (j : MarkF) : zF w (e (a,.inr j)) = 0 := by
    cases a <;> simp [w, zF, word_at, letterF, checkMsgF, flagF, apply_ite Prod.snd]
  change dF (zF w) y = _
  unfold dF
  rw [← e.sum_comp (fun i => zF w i * y i), Fintype.sum_prod_type]
  have h (a : Bool) : (∑ i : MainF ⊕ MarkF, zF w (e (a,i)) * y (e (a,i))) =
      if a = b then dF z (partF e y a) else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [he, zero_mul, Finset.sum_const_zero, add_zero]
    by_cases g : a = b <;> simp [w, zF, word_at, letterF, checkMsgF, g, dF, partF]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

theorem supportF (e : SiteF ≃ Fin n) (t : Bool) {ψ : StateF n} (h : ψ ∈ spaceF e t)
    {y : BitsF n} (hy : ψ y ≠ 0) (b : Bool) : partF e y b = encF (decodeF e y b) := by
  funext j
  let z : MainF → BitF := Pi.single j 1 + liftF j.1.val
  have hz (v : MainF → BitF) : dF z v = v j + polarF j.1.val (readF v) := by
    rw [show z = Pi.single j 1 + _ from rfl, dF_add, dF_single, one_mul, lift_dot]
  have hc : validF t (checkMsgF b z) := by
    intro c u
    by_cases f : c = b
    · simp [checkMsgF, f, hz, read_enc, encF, twiceF, pol_zero]
    · simp [checkMsgF, f, dF, pol_zero]
  have g := (space_iffF e t ψ).mp h _ hc y
  have hx : xF (wordF e (checkMsgF b z)) = 0 := by
    rw [x_sameF e (m := checkMsgF b z) (r := 0) (fun _ => rfl), word_zero]; rfl
  rw [hx, add_zero, check_dotF, hz, show quadF (checkMsgF b z t).1 = 0 by
    simp [checkMsgF, quadF, dF], zero_add] at g
  have h1 := mul_right_cancel₀ hy ((one_mul _).trans g)
  unfold signF at h1
  split_ifs at h1 with ht
  · exact (eq_neg_of_add_eq_zero_left ht).trans (negF _)
  · norm_num at h1

/- Toggling the twist in both blocks gives an involution between the full signed spaces. -/
def twistF (m : MsgF) : MsgF := fun b => ((m b).1, (m b).2 + liftF (m b).1)
theorem twist_validF {t : Bool} {m : MsgF} (h : validF t m) : validF (!t) (twistF m) := by
  intro b y
  simp only [twistF, dF_add, lift_dot, read_enc, h b y]
  cases t <;> cases b <;> simp [twiceF]

theorem twist_zF (e : SiteF ≃ Fin n) (m : MsgF) :
    zF (wordF e (twistF m)) = zF (wordF e m) +
      (zF (wordF e (checkMsgF true (liftF (m true).1))) +
       zF (wordF e (checkMsgF false (liftF (m false).1)))) := by
  funext i
  obtain ⟨⟨b,j|k⟩,rfl⟩ := e.surjective i <;> cases b <;>
    simp [zF, word_at, letterF, twistF, checkMsgF, flagF, apply_ite Prod.snd]

def deltaF (e : SiteF ≃ Fin n) (y : BitsF n) : BitF :=
  quadF (decodeF e y true) + quadF (decodeF e y false)
def actF (e : SiteF ≃ Fin n) (ψ : StateF n) : StateF n :=
  fun y => signF (deltaF e y) * ψ y

theorem stepF (e : SiteF ≃ Fin n) (y : BitsF n) (m : MsgF) (t : Bool) :
    deltaF e (y + xF (wordF e m)) +
        (quadF (twistF m (!t)).1 + dF (zF (wordF e (twistF m))) y) =
    (quadF (m t).1 + dF (zF (wordF e m)) y) + deltaF e y := by
  rw [twist_zF, dF_add, dF_add, check_dotF, check_dotF, lift_dot, lift_dot]
  unfold deltaF
  rw [decode_addF, decode_addF, quad_add, quad_add, pol_comm (decodeF e y true),
    pol_comm (decodeF e y false)]
  simp only [decodeF,twistF]
  cases t <;> simp only [Bool.not_true, Bool.not_false] <;> abel_nf <;> simp [show (2 : BitF) = 0 by decide]

theorem transferF (e : SiteF ≃ Fin n) (t : Bool) {ψ : StateF n} (h : ψ ∈ spaceF e (!t)) :
    actF e ψ ∈ spaceF e t := by
  apply (space_iffF e t _).mpr
  intro m hm y
  have g := (space_iffF e (!t) ψ).mp h _ (twist_validF hm) y
  rw [x_sameF e (m := twistF m) (r := m) (fun _ => rfl)] at g
  unfold actF
  rw [g, ← mul_assoc, ← mul_assoc, ← sign_add, ← sign_add, stepF]

theorem involF (e : SiteF ≃ Fin n) (ψ : StateF n) : actF e (actF e ψ) = ψ := by
  funext y; simp only [actF, ← mul_assoc, sign_sq, one_mul]

/- Realize the involution on the two spaces by a tensor of diagonal unitaries with no permutation. -/
theorem unitF (w : ℂ) (hw : w ^ 4 = -1) : star w * w = 1 := by
  have h : ‖w‖ ^ 4 = 1 := by rw [← norm_pow, hw, norm_neg, norm_one]
  have h1 : ‖w‖ = 1 := by
    apply pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1) (by decide : 4 ≠ 0) |>.mp
    rw [h, one_pow]
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  simp

def factorsF (e : SiteF ≃ Fin n) (w : ℂ) (i : Fin n) (a : Fin 2) : ℂ :=
  match (e.symm i).2 with
  | .inl p => if p.2 then 1 else w ^ a.val
  | .inr _ => 1

theorem unit_factorF (e : SiteF ≃ Fin n) (w : ℂ) (hw : w ^ 4 = -1) (i : Fin n) (a : Fin 2) :
    star (factorsF e w i a) * factorsF e w i a = 1 := by
  unfold factorsF
  split
  · split
    · simp
    rw [star_pow, ← mul_pow, unitF w hw, one_pow]
  · simp

def localF (e : SiteF ≃ Fin n) (w : ℂ) (hw : w ^ 4 = -1) (i : Fin n) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal (factorsF e w i), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have hg : star (Matrix.diagonal (factorsF e w i)) =
        Matrix.diagonal (fun j => star (factorsF e w i j)) := by
      ext a b
      by_cases he : a = b
      · subst b; simp [Matrix.star_apply]
      · simp [Matrix.star_apply, Matrix.diagonal_apply_ne _ he, Matrix.diagonal_apply_ne _ (Ne.symm he)]
    rw [hg, Matrix.diagonal_mul_diagonal]
    have h : (fun j => star (factorsF e w i j) * factorsF e w i j) = (fun _ => (1:ℂ)) :=
      funext (unit_factorF e w hw i)
    change Matrix.diagonal (fun j => star (factorsF e w i j) * factorsF e w i j) = 1
    rw [h]
    rfl⟩

theorem diag_actF (d : Fin n → Fin 2 → ℂ) (ψ : (Fin n → Fin 2) → ℂ) (x : Fin n → Fin 2) :
    Matrix.mulVec (tensF fun i => Matrix.diagonal (d i)) ψ x =
      (∏ i, d i (x i)) * ψ x := by
  change (∑ y : Fin n → Fin 2, (∏ i, Matrix.diagonal (d i) (x i) (y i)) * ψ y) = _
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm h)
    apply mul_eq_zero_of_left
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne (d i) hi)
  · simp

theorem phase_productF (e : SiteF ≃ Fin n) (w : ℂ) (hw : w ^ 4 = -1)
    (y : BitsF n) (h : ∀ b, partF e y b = encF (decodeF e y b)) :
    (∏ i, factorsF e w i (y i)) = signF (deltaF e y) := by
  rw [← e.prod_comp (fun i => factorsF e w i (y i)), Fintype.prod_prod_type]
  have f (b : Bool) : (∏ j : MainF ⊕ MarkF, factorsF e w (e (b,j)) (y (e (b,j)))) =
      signF (quadF (decodeF e y b)) := by
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type (α₁ := PointF) (α₂ := Bool)]
    simp only [factorsF, Equiv.symm_apply_apply, Fintype.prod_bool, ite_true,
      Bool.false_eq_true, ite_false, one_mul, Finset.prod_const_one, mul_one]
    change (∏ p : PointF, w ^ (partF e y b (p,false)).val) = _
    rw [h, Finset.prod_pow_eq_pow_sum]
    exact phaseCountF w hw _
  rw [Fintype.prod_bool, f, f, ← sign_add]
  rfl

theorem local_actF (e : SiteF ≃ Fin n) (w : ℂ) (hw : w ^ 4 = -1)
    (t : Bool) (ψ : StateF n) (h : ψ ∈ spaceF e t) :
    Matrix.mulVec (tensF fun i => (localF e w hw i : MatF)) ψ = actF e ψ := by
  funext x
  change Matrix.mulVec (tensF fun i => Matrix.diagonal (factorsF e w i)) ψ x = _
  refine (diag_actF (factorsF e w) ψ x).trans ?_
  by_cases g : ψ x = 0
  · simp [g, actF]
  exact congrArg (fun a => a * ψ x) (phase_productF e w hw x (supportF e t h g))

theorem loc_imageF (e : SiteF ≃ Fin n) (w : ℂ) (hw : w ^ 4 = -1) :
    (fun ψ => Matrix.mulVec (tensF fun i => (localF e w hw i : MatF)) ψ) ''
      (spaceF e true) = spaceF e false := by
  ext ψ
  constructor
  · rintro ⟨φ,h,rfl⟩
    change (tensF fun i => (localF e w hw i : MatF)).mulVec φ ∈ spaceF e false
    rw [local_actF e w hw true φ h]
    exact transferF e false h
  · intro h
    have g := transferF e true h
    exact ⟨actF e ψ,g,(local_actF e w hw true _ g).trans (involF e ψ)⟩

theorem perm_idF (n : ℕ) :
    (Matrix.of fun (x y : Fin n → Fin 2) =>
      if y = x ∘ (Equiv.refl (Fin n)) then (1 : ℂ) else 0) = 1 := by
  ext x y
  simp [Matrix.one_apply, eq_comm]

theorem finishF (e : SiteF ≃ Fin n) (hn : 0 < n) : wishpool_target_prop := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by decide : 0 < 4)
  refine ⟨n, codeF e true, codeF e false, negTagF, negTagF,
    hn, orthF e true, orthF e false, ⟨_, state_inF e true, state_neF e true⟩,
    ⟨_, state_inF e false, state_neF e false⟩, ⟨isoF e, iso_wt e⟩, ?_, ?_⟩
  · refine ⟨localF e w hw, Equiv.refl _, ?_⟩
    dsimp only
    rw [perm_idF, Matrix.mul_one]
    exact loc_imageF e w hw
  · rintro ⟨π,τ,h⟩
    exact no_monoF e π τ h

theorem wishpool_solution : wishpool_target_prop := by
  let : Nonempty SiteF := ⟨(false, .inr (0,0))⟩
  exact finishF (Fintype.equivFin SiteF) Fintype.card_pos
