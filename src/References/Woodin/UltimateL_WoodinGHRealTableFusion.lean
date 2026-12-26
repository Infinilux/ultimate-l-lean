import UltimateL_WoodinGHSelectorRows
import UltimateL_WoodinGHRealFormulaEdges
import UltimateL_WoodinGHMarkedMap

/-! Simultaneous real-only witness tables. The ordinary one-predicate low
basis, when explicitly supplied, is applied to a single truth table, not
separately below each real quantifier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/- Public 5-slot equality test for real pairs. Obtain it from the existing
edge formula by substituting a singleton predicate, not a new set parameter. -/
noncomputable def ghTablePair : Rt_form_m 5 :=
  gh_rt_decode_m (k := 1) (.equal 0 1) gh_real_edge_t (fun i => [0,1,2,3].get i) (fun _ => 4)

set_option maxHeartbeats 600000 in
theorem gh_table_pair {w R f g a b c D : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (ar : M.mem a R) (br : M.mem b R) (cr : M.mem c R) :
    Rt_truth_d D R ghTablePair (fun i => [a,b,f,g,c].get i) ↔ GhCodePair w f g a b c := by
  obtainₛ S,ss := ⟪{c}⟫ using J
  let v : Fin 5 → M.Domain := fun i => [a,b,f,g,c].get i
  let h : Fin 4 → Fin 5 := fun i => [0,1,2,3].get i
  have e : v ∘ h = fun i => [a,b,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  let t : Fin 1 → Fin 5 := fun _ => 4
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have vals : ∀ i, M.mem (v (h i)) R :=
    Fin.cases ar (Fin.cases br (Fin.cases fr (Fin.cases gr (fun i => i.elim0))))
  have ssub : M.MemberSubset S R := fun r rs => (ss r).mp rs ▸ cr
  have read := gh_rt_decode_truth (D := D) (E := S) (.equal 0 1) gh_real_edge_t h t v
    (fun r _ => ss r) vals
  change Rt_truth_d D R (gh_rt_decode_m (.equal 0 1) gh_real_edge_t h t) v ↔ _
  rw [e] at read
  exact read.trans ((gh_real_edge_truth Z real idx.fst ssub).trans
    ⟨fun ⟨z,h',zs⟩ => (ss z).mp zs ▸ h',fun h' => ⟨c,h',(ss c).mpr rfl⟩⟩)

private def freeSlot {k} : {n : Nat} → Fin n → Fin (k+n)
  | _+1,i => Fin.cases 0 (fun j => (freeSlot j).succ) i

private def parSlot {k} : {n : Nat} → Fin k → Fin (k+n)
  | 0,i => i
  | _+1,i => (parSlot i).succ

private theorem freeSlot_read {α k n} {v : Fin k → α} {u : Fin n → α} (j : Fin n) :
    ghPrepend v u (freeSlot j) = u j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih => exact Fin.cases rfl (fun i => ih (u := fun j => u j.succ) i) j

private theorem parSlot_read {α k n} {v : Fin k → α} {u : Fin n → α} (j : Fin k) :
    ghPrepend v u (parSlot j) = v j := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (u := fun j => u j.succ)

private def cutSlot {k} : {n : Nat} → Fin (k+n) → Fin k ⊕ Fin n
  | 0,i => .inl i
  | _+1,i => Fin.cases (.inr 0) (fun j => (cutSlot j).map id Fin.succ) i

private theorem cutSlot_read {α k n} {v : Fin k → α} {u : Fin n → α} (i : Fin (k+n)) :
    ghPrepend v u i = (cutSlot i).elim v u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Fin.cases rfl (fun j => ?_) i
    have h := ih (u := fun p => u p.succ) j
    change _ = ((cutSlot j).map id Fin.succ).elim v u
    cases hx : cutSlot j <;> simpa [hx,ghPrepend] using h

private def substSlot {k n m} (a : Fin n → Fin m) (i : Fin (k+n)) : Fin (k+m) :=
  (cutSlot i).elim parSlot (fun j => freeSlot (a j))

private theorem substSlot_read {α k n m} (v : Fin k → α) (u : Fin m → α) (a : Fin n → Fin m) :
    (ghPrepend v u) ∘ substSlot a = ghPrepend v (u ∘ a) := by
  funext i
  rw [cutSlot_read (u := u ∘ a)]
  cases hx : cutSlot i <;> simp [Function.comp_apply,substSlot,hx,parSlot_read,freeSlot_read]

/-- Relative real formula with three fixed *real* arguments, the last two
the given indexing functions. Extra slots vary over real tuples. -/
private def Tbl (R x f g : M.Domain) (n : Nat)
    (p : M.Domain → (Fin n → M.Domain) → Prop) : Prop :=
  ∃ φ : Rt_form_m (3+n), ∀ E, M.MemberSubset E R → ∀ u : Fin n → M.Domain, (∀ i, M.mem (u i) R) →
    (Rt_truth_d E R φ (ghPrepend (fun i => [x,f,g].get i) u) ↔ p E u)

private theorem tbl_rename {R x f g : M.Domain} {n m} (a : Fin n → Fin m)
    {p} (h : Tbl R x f g n p) : Tbl R x f g m (fun E u => p E (u ∘ a)) := by
  obtain ⟨φ,h⟩ := h
  refine ⟨kc_rt_rename_m φ (substSlot a),fun E es u ur => ?_⟩
  exact (kc_rt_rename_truth_l φ _ E R _).trans (by
    rw [substSlot_read]; exact h E es _ (fun i => ur (a i)))

private theorem tbl_congr {R x f g : M.Domain} {n} {p q} (h : Tbl R x f g n p)
    (eq : ∀ E, M.MemberSubset E R → ∀ u, (∀ i, M.mem (u i) R) → (p E u ↔ q E u)) :
    Tbl R x f g n q := by
  obtain ⟨φ,ph⟩ := h
  exact ⟨φ,fun E es u ur => (ph E es u ur).trans (eq E es u ur)⟩

private theorem tbl_and {R x f g : M.Domain} {n} {p q} (h : Tbl R x f g n p)
    (j : Tbl R x f g n q) : Tbl R x f g n (fun E u => p E u ∧ q E u) := by
  obtain ⟨φ,ph⟩ := h; obtain ⟨ψ,ps⟩ := j
  exact ⟨.conj φ ψ,fun E es u ur => and_congr (ph E es u ur) (ps E es u ur)⟩

private theorem tbl_not {R x f g : M.Domain} {n} {p} (h : Tbl R x f g n p) :
    Tbl R x f g n (fun E u => ¬p E u) := by
  obtain ⟨φ,ph⟩ := h
  exact ⟨.neg φ,fun E es u ur => not_congr (ph E es u ur)⟩

private theorem tbl_ex {R x f g : M.Domain} {n} {p} (h : Tbl R x f g (n+1) p) :
    Tbl R x f g n (fun E u => ∃ b, M.mem b R ∧ p E (Fin.cases b u)) := by
  obtain ⟨φ,ph⟩ := h
  refine ⟨.existsR φ,fun E es u ur => ?_⟩
  exact exists_congr fun b => and_congr_right fun br => by
    have hh := ph E es (Fin.cases b u) (Fin.cases br ur)
    simpa [ghPrepend] using hh

private abbrev TVar (n : Nat) := Fin 3 ⊕ Fin n
private def tvSlot {n} : TVar n → Fin (3+n) := Sum.elim parSlot freeSlot
private def tv {α n} (v : Fin 3 → α) (u : Fin n → α) : TVar n → α := Sum.elim v u

private theorem tv_read {α n} (v : Fin 3 → α) (u : Fin n → α) (i : TVar n) :
    ghPrepend v u (tvSlot i) = tv v u i := by
  cases i <;> simp [tvSlot,tv,freeSlot_read,parSlot_read]

private inductive Key (n : Nat) where
  | arg : TVar n → Key n
  | pair : Key n → Key n → Key n

private def Key.reindex {n m} (h : Fin n → Fin m) : Key n → Key m
  | .arg a => .arg (a.map id h)
  | .pair p q => .pair (p.reindex h) (q.reindex h)

private def Key.At {n} (w R f g : M.Domain) (v : Fin 3 → M.Domain) (u : Fin n → M.Domain) :
    Key n → M.Domain → Prop
  | .arg j,c => tv v u j = c
  | .pair p q,c => ∃ a b, M.mem a R ∧ M.mem b R ∧ p.At w R f g v u a ∧ q.At w R f g v u b ∧
      GhCodePair w f g a b c

private theorem keyAt_reindex {k m} {w R f g : M.Domain} (v : Fin 3 → M.Domain) (u : Fin m → M.Domain)
    (h : Fin k → Fin m) (p : Key k) (c : M.Domain) :
    (p.reindex h).At w R f g v u c ↔ p.At w R f g v (u ∘ h) c := by
  induction p generalizing c with
  | arg a => cases a <;> rfl
  | pair p q ih jh =>
    exact exists_congr fun a => exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr (ih a) (and_congr (jh b) Iff.rfl)

private theorem pair_vars {n} {w R x f g : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) (a b c : TVar n) :
    Tbl R x f g n (fun _ u => GhCodePair w f g (tv (fun i => [x,f,g].get i) u a)
      (tv (fun i => [x,f,g].get i) u b) (tv (fun i => [x,f,g].get i) u c)) := by
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  let τ : Fin 5 → Fin (3+n) := fun i => [tvSlot a,tvSlot b,parSlot 1,parSlot 2,tvSlot c].get i
  refine ⟨kc_rt_rename_m ghTablePair τ,fun E _ u ur => ?_⟩
  have rr (j : TVar n) : M.mem (tv v u j) R := by
    cases j with
    | inl a => exact vr a
    | inr a => exact ur a
  have eq : ghPrepend v u ∘ τ = fun i => [tv v u a,tv v u b,f,g,tv v u c].get i :=
    funext (Fin.cases (tv_read v u a) (Fin.cases (tv_read v u b)
      (Fin.cases (parSlot_read 1) (Fin.cases (parSlot_read 2) (Fin.cases (tv_read v u c) (fun j => j.elim0))))))
  have h := kc_rt_rename_truth_l ghTablePair τ E R (ghPrepend v u)
  rw [eq] at h
  exact h.trans (gh_table_pair Z real idx (rr a) (rr b) (rr c))

private theorem key_formula {n} {w R x f g : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R)
    (p : Key n) :
    Tbl R x f g (n+1) (fun _ u => p.At w R f g (fun i => [x,f,g].get i) (u ∘ Fin.succ) (u 0)) := by
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  induction p with
  | arg a =>
    let j := a.map id Fin.succ
    refine ⟨.equal (tvSlot j) 0,fun E es u ur => ?_⟩
    change ghPrepend v u (tvSlot j) = u 0 ↔ _
    rw [tv_read]; cases a <;> rfl
  | pair p q ih jh =>
    let u₁ : Fin (n+1) → Fin (n+3) := Fin.cases 1 (fun i => i.succ.succ.succ)
    let u₂ : Fin (n+1) → Fin (n+3) := Fin.cases 0 (fun i => i.succ.succ.succ)
    have pp := tbl_rename u₁ ih
    have qq := tbl_rename u₂ jh
    have bb := pair_vars Z (n := n+3) real idx vr (.inr 1) (.inr 0) (.inr 2)
    apply tbl_congr (tbl_ex (tbl_ex (tbl_and pp (tbl_and qq bb))))
    intro E es u ur
    constructor
    · rintro ⟨a,ar,b,br,p',q',h⟩
      exact ⟨a,b,ar,br,p',q',h⟩
    · rintro ⟨a,b,ar,br,p',q',h⟩
      exact ⟨a,ar,b,br,p',q',h⟩

private theorem key_exists {n} {w R x f g : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R)
    (u : Fin n → M.Domain) (ur : ∀ j, M.mem (u j) R) (p : Key n) :
    ∃ c, M.mem c R ∧ p.At w R f g (fun i => [x,f,g].get i) u c := by
  induction p with
  | arg a =>
    cases a with
    | inl i => exact ⟨_,vr i,rfl⟩
    | inr i => exact ⟨_,ur i,rfl⟩
  | pair p q ih jh =>
    obtain ⟨a,ar,ap⟩ := ih; obtain ⟨b,br,bq⟩ := jh
    obtain ⟨c,ab⟩ := gh_codePair_exists Z real.1 idx
      (fn0_of_function_l K ((real.2 a).mp ar)) (fn0_of_function_l K ((real.2 b).mp br))
    exact ⟨c,(real.2 c).mpr (fn0_function_l K ab.1),a,b,ar,br,ap,bq,ab⟩

private theorem key_unique {n} {w R f g : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (v : Fin 3 → M.Domain) (u : Fin n → M.Domain) (p : Key n) {c d}
    (hc : p.At w R f g v u c) (hd : p.At w R f g v u d) : c=d := by
  induction p generalizing c d with
  | arg a => exact hc.symm.trans hd
  | pair p q ih jh =>
    obtain ⟨a,b,ar,br,ap,bq,ab⟩ := hc
    obtain ⟨a',b',_,_,ap',bq',ab'⟩ := hd
    obtain rfl := ih ap ap'; obtain rfl := jh bq bq'
    exact gh_pair_unique Z idx (fn0_of_function_l K ((real.2 a).mp ar))
      (fn0_of_function_l K ((real.2 b).mp br)) ab ab'

private def tupleKey : (n : Nat) → Key n
  | 0 => .arg (.inl 1)
  | n+1 => .pair (.arg (.inr 0)) ((tupleKey n).reindex Fin.succ)

private def tagKey {n} : Nat → Key n → Key n
  | 0,p => .pair (.arg (.inl 1)) p
  | i+1,p => .pair (.arg (.inl 2)) (tagKey i p)

private abbrev entryKey (i n : Nat) : Key n := tagKey i (tupleKey n)

private theorem tuple_inj {n} {w R x f g : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) {u v : Fin n → M.Domain} {c}
    (h : (tupleKey n).At w R f g (fun i => [x,f,g].get i) u c)
    (b : (tupleKey n).At w R f g (fun i => [x,f,g].get i) v c) : u=v := by
  induction n generalizing c with
  | zero => exact funext (fun i => i.elim0)
  | succ n ih =>
    obtain ⟨a,d,ar,dr,ha,hd,p⟩ := h
    obtain ⟨e,l,er,lr,he,hl,q⟩ := b
    have fn := fun z (h : M.mem z R) => fn0_of_function_l K ((real.2 z).mp h)
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (fn _ ar) (fn _ dr) (fn _ er) (fn _ lr) p q
    have s := ih ((keyAt_reindex _ _ _ _ _).mp hd) ((keyAt_reindex _ _ _ _ _).mp hl)
    exact funext (Fin.cases (ha.trans he.symm) (fun i => congrFun s i))

private theorem tags_inj {n m} {w R x f g : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (p : Key n) (q : Key m) (u : Fin n → M.Domain) (v : Fin m → M.Domain)
    {i j c} (h : (tagKey i p).At w R f g (fun k => [x,f,g].get k) u c)
    (b : (tagKey j q).At w R f g (fun k => [x,f,g].get k) v c) :
    i=j ∧ ∃ d, p.At w R f g (fun k => [x,f,g].get k) u d ∧ q.At w R f g (fun k => [x,f,g].get k) v d := by
  have fn := fun z (h : M.mem z R) => fn0_of_function_l K ((real.2 z).mp h)
  have ne := gh_index_distinct Z real.1 idx
  induction i generalizing j c with
  | zero =>
    cases j with
    | zero =>
      obtain ⟨a,d,ar,dr,_,hd,hc⟩ := h
      obtain ⟨a',d',ar',dr',_,hd',hc'⟩ := b
      obtain ⟨_,rfl⟩ := gh_codePair_inj Z idx (fn _ ar) (fn _ dr) (fn _ ar') (fn _ dr') hc hc'
      exact ⟨rfl,d,hd,hd'⟩
    | succ j =>
      obtain ⟨a,d,ar,dr,ha,_,hc⟩ := h
      obtain ⟨a',d',ar',dr',ha',_,hc'⟩ := b
      exact (ne (ha.trans ((gh_codePair_inj Z idx (fn _ ar) (fn _ dr) (fn _ ar') (fn _ dr') hc hc').1.trans ha'.symm))).elim
  | succ i ih =>
    cases j with
    | zero =>
      obtain ⟨a,d,ar,dr,ha,_,hc⟩ := h
      obtain ⟨a',d',ar',dr',ha',_,hc'⟩ := b
      exact (ne (ha'.trans ((gh_codePair_inj Z idx (fn _ ar') (fn _ dr') (fn _ ar) (fn _ dr) hc' hc).1.trans ha.symm))).elim
    | succ j =>
      obtain ⟨a,d,ar,dr,_,hd,hc⟩ := h
      obtain ⟨a',d',ar',dr',_,hd',hc'⟩ := b
      obtain ⟨_,rfl⟩ := gh_codePair_inj Z idx (fn _ ar) (fn _ dr) (fn _ ar') (fn _ dr') hc hc'
      obtain ⟨eq,s⟩ := ih hd hd'
      exact ⟨congrArg Nat.succ eq,s⟩

private theorem tbl_raw {R x f g : M.Domain} {n} (q : Rt_form_m n) :
    Tbl R x f g n (fun E u => Rt_truth_d E R q u) := by
  refine ⟨kc_rt_rename_m q freeSlot,fun E _ u _ => ?_⟩
  have eq : ghPrepend (fun i => [x,f,g].get i) u ∘ freeSlot = u := funext freeSlot_read
  exact (kc_rt_rename_truth_l q _ E R _).trans (Iff.of_eq (congrArg (Rt_truth_d E R q) eq))

private theorem tbl_vec_ex {R x f g : M.Domain} {m n} {p}
    (h : Tbl R x f g (m+n) p) :
    Tbl R x f g m (fun E v => ∃ u : Fin n → M.Domain, (∀ i,M.mem (u i) R) ∧ p E (ghPrepend v u)) := by
  induction n with
  | zero =>
    exact tbl_congr h (fun E _ u _ => ⟨fun hu => ⟨Fin.elim0,(fun i => i.elim0),hu⟩,
      fun ⟨_,_,hu⟩ => hu⟩)
  | succ n ih =>
    apply tbl_congr (ih (tbl_ex h))
    intro E es v vr
    constructor
    · rintro ⟨u,ur,a,ar,yes⟩
      exact ⟨Fin.cases a u,Fin.cases ar ur,by simpa [ghPrepend] using yes⟩
    · rintro ⟨u,ur,yes⟩
      exact ⟨u ∘ Fin.succ,fun i => ur i.succ,u 0,ur 0,yes⟩

private theorem tbl_or {R x f g : M.Domain} {n} {p q} (h : Tbl R x f g n p)
    (j : Tbl R x f g n q) : Tbl R x f g n (fun E u => p E u ∨ q E u) :=
  tbl_congr (tbl_not (tbl_and (tbl_not h) (tbl_not j))) (fun E _ u _ => by
    by_cases a : p E u <;> by_cases b : q E u <;> simp [a,b])

private theorem tbl_finite_or {R x f g : M.Domain} {n l} {p : Fin l → _}
    (h : ∀ i, Tbl R x f g n (p i)) : Tbl R x f g n (fun E u => ∃ i, p i E u) := by
  induction l with
  | zero => exact ⟨.falsum,fun _ _ _ _ => ⟨False.elim,fun ⟨i,_⟩ => i.elim0⟩⟩
  | succ l ih =>
    apply tbl_congr (tbl_or (h 0) (ih (fun i => h i.succ)))
    exact fun E _ u _ => ⟨fun h => h.elim (fun z => ⟨0,z⟩) (fun ⟨i,z⟩ => ⟨i.succ,z⟩),
      fun ⟨i,z⟩ => Fin.cases (fun z => Or.inl z) (fun i z => Or.inr ⟨i,z⟩) i z⟩

private theorem tbl_one_column {R w x f g : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) {n} (i : Nat) (q : Rt_form_m n) :
    Tbl R x f g 1 (fun E v => ∃ u : Fin n → M.Domain, (∀ k,M.mem (u k) R) ∧
      (entryKey i n).At w R f g (fun k => [x,f,g].get k) u (v 0) ∧ Rt_truth_d E R q u) := by
  let τ : Fin (n+1) → Fin (1+n) := Fin.cases (parSlot 0) (fun k => freeSlot k)
  have key := tbl_rename τ (key_formula Z real idx vr (entryKey i n))
  have val := tbl_rename (freeSlot (k := 1)) (tbl_raw (R := R) (x := x) (f := f) (g := g) q)
  apply tbl_congr (tbl_vec_ex (m := 1) (n := n) (tbl_and key val))
  intro E es v vs
  refine exists_congr fun u => and_congr_right fun _ => ?_
  have eq : (ghPrepend v u ∘ τ) ∘ Fin.succ = u := funext (fun k => freeSlot_read k)
  have eq' : (ghPrepend v u ∘ τ) 0 = v 0 := parSlot_read 0
  have eq'' : (ghPrepend v u) ∘ (freeSlot (k := 1)) = u := funext freeSlot_read
  simp only [eq,eq',eq'']

private def tbReadSlots {n} : Fin (n+1) → Term (n+3) :=
  Fin.cases .newest (fun j => .bound j.succ.succ.succ)

private noncomputable def tbReadSchema {n} (φ : Rt_form_m (n+1)) : UnarySchema (n+2) :=
  ⟨closedₛ[rt_lower_closed_l φ (.bound 1) (.bound 2) tbReadSlots rfl rfl
      (Fin.cases rfl (fun _ => rfl))]
    rt_lower_m φ (.bound 1) (.bound 2) tbReadSlots⟩

include Z in
private theorem tbl_separate {R x f g E : M.Domain} {p} (h : Tbl R x f g 1 p) (es : M.MemberSubset E R) :
    ∃ C, ∀ c, M.mem c C ↔ M.mem c R ∧ p E (fun _ => c) := by
  obtain ⟨φ,read⟩ := h
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  let ρ : Env M 5 := ⟨Fin.cases E (Fin.cases R v),fun _ => R⟩
  obtain ⟨C,eq⟩ := ZF.separation_exists_d Z (tbReadSchema φ) ρ R
  refine ⟨C,fun c => (eq c).trans (and_congr_right fun cr => ?_)⟩
  have vals : (fun i : Fin 4 => (tbReadSlots i).eval (ρ.push c)) = ghPrepend v (fun _ : Fin 1 => c) :=
    funext (Fin.cases rfl (fun _ => rfl))
  simp only [tbReadSchema,schema_eval,Definitional.ClosedFormula.erase_of_open]
  change Formula.satisfies (ρ.push c) (rt_lower_m φ (.bound 1) (.bound 2) tbReadSlots) ↔ _
  exact (rt_lower_sat_l Z.1 φ _ _ _ _).trans (vals ▸ read E es (fun _ => c) (fun _ => cr))

/-- Construct the single separated set containing all tagged answers of all
finite-arity queries, uniformly for every tuple of reals. -/
private theorem actual_table {R w x f g E : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) (es : M.MemberSubset E R)
    {l} (arity : Fin l → Nat) (q : ∀ i, Rt_form_m (arity i)) :
    ∃ C, M.MemberSubset C R ∧ ∀ i (u : Fin (arity i) → M.Domain), (∀ j,M.mem (u j) R) →
      ∀ c, M.mem c R → (entryKey i.val (arity i)).At w R f g (fun j => [x,f,g].get j) u c →
        (M.mem c C ↔ Rt_truth_d E R (q i) u) := by
  obtain ⟨C,cc⟩ := tbl_separate Z
    (tbl_finite_or (fun i : Fin l => tbl_one_column Z real idx vr i.val (q i))) es
  refine ⟨C,fun _ hc => ((cc _).mp hc).1,?_⟩
  intro i u ur c cr hu
  constructor
  · intro cC
    obtain ⟨j,a,ar,hd,pass⟩ := ((cc c).mp cC).2
    obtain ⟨ji,_,du,da⟩ := tags_inj Z real idx _ _ _ _ hu hd
    obtain rfl : i=j := Fin.ext ji
    obtain rfl := tuple_inj Z real idx du da
    exact pass
  · intro yes
    exact (cc c).mpr ⟨cr,i,u,ur,hu,yes⟩

private def lookup {n} (i : Nat) (w R x f g C : M.Domain) (u : Fin n → M.Domain) : Prop :=
  ∃ c, M.mem c R ∧ (entryKey i n).At w R f g (fun j => [x,f,g].get j) u c ∧ M.mem c C

private theorem tbl_lookup {R w x f g : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) (i n : Nat) :
    Tbl R x f g n (lookup i w R x f g) := by
  have bit : Tbl R x f g (n+1) (fun C u => M.mem (u 0) C) :=
    ⟨.holds 0,fun _ _ _ _ => Iff.rfl⟩
  exact tbl_ex (tbl_and (key_formula Z real idx vr (entryKey i n)) bit)

private theorem sel_eq {R w x f g C : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    {n i} (u : Fin n → M.Domain) {c} (cr : M.mem c R)
    (key : (entryKey i n).At w R f g (fun j => [x,f,g].get j) u c) :
    lookup i w R x f g C u ↔ M.mem c C := by
  refine ⟨fun ⟨d,_,dk,dc⟩ => ?_,fun cc => ⟨c,cr,key,cc⟩⟩
  exact key_unique Z real idx _ _ _ dk key ▸ dc

private noncomputable def decodedCol {R w x f g : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) (C : M.Domain) : M.Domain := by
  classical
  exact if hc : M.MemberSubset C R then Classical.choose (tbl_separate Z (tbl_lookup Z real idx vr 0 1) hc) else C

private theorem col_read {R w x f g C : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) (hc : M.MemberSubset C R) (c) :
    M.mem c (decodedCol Z real idx vr C) ↔ M.mem c R ∧ lookup 0 w R x f g C (fun _ : Fin 1 => c) := by
  classical
  simp only [decodedCol,dite_eq_left hc]
  exact Classical.choose_spec (tbl_separate Z (tbl_lookup Z real idx vr 0 1) hc) c

private theorem tbl_decode_query {R w x f g : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) {n m} (q : Rt_form_m n) (a : Fin n → Fin (3+m)) :
    Tbl R x f g m (fun C u => Rt_truth_d (decodedCol Z real idx vr C) R q (ghPrepend (fun j => [x,f,g].get j) u ∘ a)) := by
  obtain ⟨read,rd⟩ := tbl_lookup Z real idx vr 0 1
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  refine ⟨gh_rt_decode_m read q a parSlot,fun C cs u ur => ?_⟩
  have eq : ghPrepend v u ∘ parSlot = v := funext parSlot_read
  apply gh_rt_decode_truth read q a parSlot (ghPrepend v u) _ (fun i => gh_prepend_all (v := v) (u := u) (P := fun y => M.mem y R) vr ur (a i))
  intro y yr
  rw [eq]
  exact ((col_read Z real idx vr cs y).trans (and_iff_right yr)).trans
    (rd C cs (fun _ => y) (fun _ => yr)).symm

private theorem tbl_all {R x f g : M.Domain} {m n} {p}
    (h : Tbl R x f g (m+n) p) :
    Tbl R x f g m (fun E v => ∀ u : Fin n → M.Domain, (∀ i,M.mem (u i) R) → p E (ghPrepend v u)) := by
  apply tbl_congr (tbl_not (tbl_vec_ex (m := m) (n := n) (tbl_not h)))
  intro _ _ _ _
  exact ⟨fun no u ur => Classical.byContradiction (fun bad => no ⟨u,ur,bad⟩),
    fun ok ⟨u,ur,bad⟩ => bad (ok u ur)⟩

private theorem tbl_iff {R x f g : M.Domain} {n} {p q} (h : Tbl R x f g n p)
    (j : Tbl R x f g n q) : Tbl R x f g n (fun E u => p E u ↔ q E u) := by
  apply tbl_congr (tbl_and (tbl_not (tbl_and h (tbl_not j))) (tbl_not (tbl_and j (tbl_not h))))
  intro E _ u _
  by_cases a : p E u <;> by_cases b : q E u <;> simp [a,b]

private theorem tbl_finite_all {R x f g : M.Domain} {n l} {p : Fin l → _}
    (h : ∀ i, Tbl R x f g n (p i)) : Tbl R x f g n (fun E u => ∀ i, p i E u) := by
  apply tbl_congr (tbl_not (tbl_finite_or (fun i => tbl_not (h i))))
  intro E _ u _
  exact ⟨fun no i => Classical.byContradiction (fun bad => no ⟨i,bad⟩),fun ok ⟨i,bad⟩ => bad (ok i)⟩

private theorem tbl_forall_one {R x f g : M.Domain} {n} {p} (h : Tbl R x f g (n+1) p) :
    Tbl R x f g n (fun E u => ∀ b,M.mem b R → p E (Fin.cases b u)) := by
  apply tbl_congr (tbl_not (tbl_ex (tbl_not h)))
  intro E _ u _
  exact ⟨fun no b br => Classical.byContradiction (fun bad => no ⟨b,br,bad⟩),fun ok ⟨b,br,bad⟩ => bad (ok b br)⟩

private theorem tbl_close {R x f g : M.Domain} {n} {p} (h : Tbl R x f g n p) :
    Tbl R x f g 0 (fun E _ => ∀ u : Fin n → M.Domain, (∀ i, M.mem (u i) R) → p E u) := by
  induction n with
  | zero =>
    apply tbl_congr h
    intro E _ v hv
    exact ⟨fun hit u _ => (show v=u from funext (fun j => j.elim0)) ▸ hit,fun h => h v hv⟩
  | succ n ih =>
    apply tbl_congr (ih (tbl_forall_one h))
    intro E _ _ _
    constructor
    · intro h u ur
      have e : Fin.cases (u 0) (u ∘ Fin.succ) = u := funext (Fin.cases rfl (fun _ => rfl))
      exact e ▸ h (u ∘ Fin.succ) (fun i => ur i.succ) (u 0) (ur 0)
    · intro h u ur b br
      exact h (Fin.cases b u) (Fin.cases br ur)

private theorem tbl_decoded_raw {R w x f g : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) {n} (q : Rt_form_m n) :
    Tbl R x f g n (fun C u => Rt_truth_d (decodedCol Z real idx vr C) R q u) := by
  apply tbl_congr (tbl_decode_query Z real idx vr q (freeSlot (k := 3)))
  intro C _ u _
  exact Iff.of_eq (congrArg (Rt_truth_d (decodedCol Z real idx vr C) R q) (funext freeSlot_read))

private def PositiveRow (R x f g : M.Domain) {n : Nat} (p : (Fin n → M.Domain) → Prop) : Prop :=
  ∃ ψ : Rt_form_m (3+n), ∀ u, (∀ j,M.mem (u j) R) → (p u ↔
    ∃ D, M.MemberSubset D R ∧ Rt_truth_d D R ψ (ghPrepend (fun j => [x,f,g].get j) u))

/-- A single low bit of the encoded table suffices. Only one existential
real is used to evaluate the key, so moving its set certificate out costs no
choice indexed by reals. -/
private theorem low_key {R w x f g : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) {n} (k : Key n)
    {bit : M.Domain → Prop} (low : GhSigma21 R x f g bit) :
    PositiveRow R x f g (fun u => ∃ c, M.mem c R ∧
      k.At w R f g (fun j => [x,f,g].get j) u c ∧ bit c) := by
  obtain ⟨σ,read⟩ := low
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  have sp : Tbl R x f g 1 (fun D u => Rt_truth_d D R σ (fun i => [u 0,x,f,g].get i)) := by
    refine ⟨σ,fun D _ u _ => ?_⟩
    exact Iff.of_eq (congrArg (Rt_truth_d D R σ) (funext (Fin.cases rfl (fun _ => rfl))))
  obtain ⟨ψ,q⟩ := tbl_ex (tbl_and (key_formula Z real idx vr k) (tbl_rename (fun _ : Fin 1 => (0 : Fin (n+1))) sp))
  refine ⟨ψ,fun u ur => ?_⟩
  constructor
  · rintro ⟨c,cr,ck,bc⟩
    obtain ⟨D,ds,h⟩ := (read c cr).mp bc
    exact ⟨D,ds,(q D ds u ur).mpr ⟨c,cr,ck,h⟩⟩
  · rintro ⟨D,ds,h⟩
    obtain ⟨c,cr,ck,a⟩ := (q D ds u ur).mp h
    exact ⟨c,cr,ck,(read c cr).mpr ⟨D,ds,a⟩⟩

private theorem exact_fusion {R w x f g : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) (test : Rt_form_m 3)
    {l} (arity : Fin l → Nat) (q : ∀ i, Rt_form_m (arity i))
    (start : ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R test (fun i => [x,f,g].get i))
    (basis : ∀ p : Rt_form_m 3, (∃ E, M.MemberSubset E R ∧ Rt_truth_d E R p (fun j => [x,f,g].get j)) →
      ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R p (fun j => [x,f,g].get j) ∧ GhDelta21 R x f g E) :
    ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R test (fun j => [x,f,g].get j) ∧ GhDelta21 R x f g E ∧
      ∀ i, PositiveRow R x f g (fun u => Rt_truth_d E R (q i) u) := by
  let v : Fin 3 → M.Domain := fun j => [x,f,g].get j
  let nn : Fin (l+1) → Nat := Fin.cases 1 arity
  let qq : (i : Fin (l+1)) → Rt_form_m (nn i) := Fin.cases (show Rt_form_m 1 from .holds 0) q
  let col := decodedCol Z real idx vr
  let good (C : M.Domain) := ∀ i (u : Fin (nn i) → M.Domain), (∀ j,M.mem (u j) R) →
    (lookup i.val w R x f g C u ↔ Rt_truth_d (col C) R (qq i) u)
  have goodForm : Tbl R x f g 0 (fun C _ => good C) := tbl_finite_all (fun i =>
    tbl_close (tbl_iff (tbl_lookup Z real idx vr i.val (nn i)) (tbl_decoded_raw Z real idx vr (qq i))))
  have goalForm : Tbl R x f g 0 (fun C _ => Rt_truth_d (col C) R test v) :=
    tbl_decode_query (m := 0) Z real idx vr test id
  obtain ⟨p,under⟩ := tbl_and goalForm goodForm
  have spec C (cr : M.MemberSubset C R) : Rt_truth_d C R p v ↔ Rt_truth_d (col C) R test v ∧ good C :=
    under C cr Fin.elim0 (fun j => j.elim0)
  have someC : ∃ C, M.MemberSubset C R ∧ Rt_truth_d C R p v := by
    obtain ⟨E,es,ep⟩ := start
    obtain ⟨C,cs,correct⟩ := actual_table Z real idx vr es nn qq
    have agrees i (u : Fin (nn i) → M.Domain) (ur : ∀ j, M.mem (u j) R) :
        lookup i.val w R x f g C u ↔ Rt_truth_d E R (qq i) u := by
      obtain ⟨c,cr,key⟩ := key_exists Z real idx vr u ur (entryKey i.val (nn i))
      exact (sel_eq Z real idx u cr key).trans (correct i u ur c cr key)
    have same : col C=E := Z.1.eq_of_same_members _ _ (fun z => by
      refine (col_read Z real idx vr cs z).trans ?_
      constructor
      · rintro ⟨zr,yes⟩
        exact (agrees 0 (fun _ => z) (fun _ => zr)).mp yes
      · intro ze
        exact ⟨es _ ze,(agrees 0 (fun _ => z) (fun _ => es _ ze)).mpr ze⟩)
    exact ⟨C,cs,(spec C cs).mpr ⟨same.symm ▸ ep,fun i u ur => same.symm ▸ agrees i u ur⟩⟩
  obtain ⟨C,cs,h,lo⟩ := basis p someC
  obtain ⟨truth,ok⟩ := (spec C cs).mp h
  have pos i : PositiveRow R x f g (fun u => Rt_truth_d (col C) R (qq i) u) := by
    obtain ⟨ψ,rd⟩ := low_key Z real idx vr (entryKey i.val (nn i)) lo.1
    exact ⟨ψ,fun u ur => (ok i u ur).symm.trans (rd u ur)⟩
  have cv {Q : M.Domain → Prop} (h : PositiveRow R x f g (n := 1) (fun u => Q (u 0))) :
      GhSigma21 R x f g Q := by
    obtain ⟨ψ,read⟩ := h
    exact ⟨ψ,fun y yr => (read (fun _ => y) (fun _ => yr)).trans (exists_congr fun D =>
      and_congr_right fun _ => Iff.of_eq (congrArg (Rt_truth_d D R ψ)
        (funext (Fin.cases rfl (fun _ => rfl)))))⟩
  have pos0 : GhSigma21 R x f g (fun y => M.mem y (col C)) := cv (pos 0)
  have neg0 : GhSigma21 R x f g (fun y => ¬ M.mem y (col C)) := by
    apply cv
    obtain ⟨ψ,read⟩ := low_key Z real idx vr (entryKey 0 1) lo.2
    refine ⟨ψ,fun u ur => Iff.trans ?_ (read u ur)⟩
    obtain ⟨c,cr,key⟩ := key_exists Z real idx vr u ur (entryKey 0 1)
    have val : M.mem c C ↔ M.mem (u 0) (col C) := (sel_eq Z real idx u cr key).symm.trans (ok 0 u ur)
    constructor
    · exact fun no => ⟨c,cr,key,fun cc => no (val.mp cc)⟩
    · rintro ⟨d,_,kd,no⟩ yes
      obtain rfl := key_unique Z real idx _ _ _ key kd
      exact no (val.mpr yes)
  exact ⟨col C,fun y hy => ((col_read Z real idx vr cs y).mp hy).1,
    truth,⟨pos0,neg0⟩,fun i => pos i.succ⟩

/-- For arbitrary source formulas and finite lists of arbitrary-arity
queries, ordinary unary-set basis at the *three given real parameters*
suffices for a single low witness with all rows. No branch selector, scales,
OD of the initial code or choice indexed by reals is assumed. -/
theorem gh_fuse_finite_real_queries {R w x f g : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) (test : Rt_form_m 3) (qs : List GhRealQuery)
    (start : ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R test (fun j => [x,f,g].get j))
    (basis : ∀ p : Rt_form_m 3, (∃ E, M.MemberSubset E R ∧ Rt_truth_d E R p (fun j => [x,f,g].get j)) →
      ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R p (fun j => [x,f,g].get j) ∧ GhDelta21 R x f g E) :
    ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R test (fun j => [x,f,g].get j) ∧
      GhDelta21 R x f g E ∧ GhSigmaRows R E (fun j => [x,f,g].get j) qs := by
  let arity (i : Fin qs.length) := (qs.get i).1+1
  let q (i : Fin qs.length) : Rt_form_m (arity i) := (qs.get i).2
  obtain ⟨E,es,yes,low,rows⟩ := exact_fusion Z real idx vr test arity q start basis
  refine ⟨E,es,yes,low,?_⟩
  intro n p mem
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
  have packed := rows i
  change PositiveRow R x f g (fun u => Rt_truth_d E R (qs.get i).2 u) at packed
  rw [eq] at packed
  obtain ⟨ψ,rd⟩ := packed
  refine ⟨ψ,fun u ur y yr => ?_⟩
  let v : Fin 3 → M.Domain := fun j => [x,f,g].get j
  have t : (fun i : Fin n => (Fin.cases y u : Fin (n+1) → M.Domain) i.succ) = u := funext (fun _ => rfl)
  have eqv : ghPrepend v (Fin.cases y u) = Fin.cases y (ghPrepend v u) := by
    change (Fin.cases y (ghPrepend v (fun i => (Fin.cases y u : Fin (n+1) → M.Domain) i.succ)) : Fin (3+n+1) → M.Domain) = _
    rw [t]
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  exact (rd (Fin.cases y u) (Fin.cases yr ur)).trans (exists_congr fun D =>
    and_congr_right fun _ => Iff.of_eq (congrArg (Rt_truth_d D R ψ) eqv))

#print axioms gh_fuse_finite_real_queries

#print axioms gh_table_pair
end UltimateL.Intro.RankMarker
