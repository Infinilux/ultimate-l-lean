import UltimateL_WoodinGHRealFormulaEdges

/-! Read an arbitrary fixed formula on the actual raw graph by quantifiers
only over reals. Equality is predecessor equality. In particular the
native seed test and the selected ordinal-definition formula can be
compiled without naming a seed, ordinal, or additional real set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal Descriptive Pmax
open UltimateL.Intro.Remark44.Bounded
universe u
variable {M : Structure.{u}}

private def rawSlot {n} (t : Term n) (h : t.freeSupport = []) : Fin n :=
  match t with
  | .bound i => i
  | .free _ => nomatch h

private theorem rawSlot_eq {n} (t : Term n) (h : t.freeSupport = []) (ρ : Env M n) :
    ρ.bound (rawSlot t h) = t.eval ρ := by
  cases t with
  | bound _ => rfl
  | free _ => cases h

private noncomputable def rtImp {n} (φ ψ : Rt_form_m n) : Rt_form_m n :=
  .neg (.conj φ (.neg ψ))

private noncomputable def rtIff {n} (φ ψ : Rt_form_m n) : Rt_form_m n :=
  .conj (rtImp φ ψ) (rtImp ψ φ)

private theorem rtImp_truth {A R : M.Domain} {n} (φ ψ : Rt_form_m n) (v : Fin n → M.Domain) :
    Rt_truth_d A R (rtImp φ ψ) v ↔ (Rt_truth_d A R φ v → Rt_truth_d A R ψ v) :=
  ⟨fun h a => Classical.byContradiction (fun nb => h ⟨a,nb⟩),fun h p => p.2 (h p.1)⟩

private theorem rtIff_truth {A R : M.Domain} {n} (φ ψ : Rt_form_m n) (v : Fin n → M.Domain) :
    Rt_truth_d A R (rtIff φ ψ) v ↔ (Rt_truth_d A R φ v ↔ Rt_truth_d A R ψ v) := by
  simp only [rtIff,Rt_truth_d,rtImp_truth]
  exact iff_iff_implies_and_implies.symm

private noncomputable def edgeAt {m} (p q i j : Fin m) : Rt_form_m m :=
  kc_rt_rename_m gh_real_edge_t (fun k => [i,j,p,q].get k)

/-- Compile fixed set-language syntax with domain exactly R, interpreting
its membership by the genuine binary decoding of the set-of-reals E. -/
noncomputable def gh_real_raw_t : {n m : Nat} → (φ : Formula 1 n) → φ.FreeClosed →
    Fin m → Fin m → (Fin n → Fin m) → Rt_form_m m
  | _, _, .falsum, _, _, _, _ => .falsum
  | _, _, .truth, _, _, _, _ => .neg .falsum
  | _, _, .mem a b, h, p, q, t => edgeAt p q (t (rawSlot a h.1)) (t (rawSlot b h.2))
  | _, _, .atom .extensionalEq _ v, h, p, q, t =>
    .forallR (rtIff (edgeAt p.succ q.succ 0 (t (rawSlot (v 0) (h 0))).succ)
      (edgeAt p.succ q.succ 0 (t (rawSlot (v 1) (h 1))).succ))
  | _, _, .atom .subset _ v, h, p, q, t =>
    .forallR (rtImp (edgeAt p.succ q.succ 0 (t (rawSlot (v 0) (h 0))).succ)
      (edgeAt p.succ q.succ 0 (t (rawSlot (v 1) (h 1))).succ))
  | _, _, .neg φ, h, p, q, t => .neg (gh_real_raw_t φ h p q t)
  | _, _, .conj φ ψ, h, p, q, t => .conj (gh_real_raw_t φ h.1 p q t) (gh_real_raw_t ψ h.2 p q t)
  | _, _, .disj φ ψ, h, p, q, t =>
    .neg (.conj (.neg (gh_real_raw_t φ h.1 p q t)) (.neg (gh_real_raw_t ψ h.2 p q t)))
  | _, _, .imp φ ψ, h, p, q, t => rtImp (gh_real_raw_t φ h.1 p q t) (gh_real_raw_t ψ h.2 p q t)
  | _, _, .iff φ ψ, h, p, q, t => rtIff (gh_real_raw_t φ h.1 p q t) (gh_real_raw_t ψ h.2 p q t)
  | _, _, .existsE φ, h, p, q, t =>
    .existsR (gh_real_raw_t φ h p.succ q.succ (Fin.cases 0 (Fin.succ ∘ t)))
  | _, _, .forallE φ, h, p, q, t =>
    .forallR (gh_real_raw_t φ h p.succ q.succ (Fin.cases 0 (Fin.succ ∘ t)))

variable (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
variable {ω R E P f g : M.Domain}
    (real : Baire_d J ω R) (idx : Kc_index_d J ω f g) (sub : M.MemberSubset E R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair ω f g a b c ∧ M.mem c E)
include real idx sub read in
private theorem edgeAt_truth {m} (v : Fin m → M.Domain) (p q i j : Fin m)
    (hf : v p = f) (hg : v q = g) (hi : M.mem (v i) R) (hj : M.mem (v j) R) :
    Rt_truth_d E R (edgeAt p q i j) v ↔ Rd_entry_d (v i) (v j) P := by
  have eq : v ∘ (fun k : Fin 4 => [i,j,p,q].get k) = fun k => [v i,v j,f,g].get k :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases hf (Fin.cases hg (fun z => z.elim0)))))
  unfold edgeAt
  rw [kc_rt_rename_truth_l,eq]
  exact gh_real_edge_exact Z real idx sub read hi hj

set_option maxHeartbeats 1400000 in
include real idx sub read in
theorem gh_real_raw_truth (hne : ∃ a, M.mem a R) {n m}
    (φ : Formula 1 n) (cl : φ.FreeClosed) (p q : Fin m)
    (t : Fin n → Fin m) (v : Fin m → M.Domain) (hf : v p = f) (hg : v q = g)
    (ρ : Env (smdl_structure_l J (R := P) hne) n)
    (ht : ∀ i, v (t i) = (ρ.bound i).val) :
    Rt_truth_d E R (gh_real_raw_t φ cl p q t) v ↔ Formula.satisfies ρ φ := by
  let L := smdl_structure_l J (R := P) hne
  induction φ generalizing m <;> simp only [Definitional.Formula.FreeClosed] at cl
  case falsum => exact (Formula.satisfies_falsum_iff ρ).symm
  case truth => exact ⟨fun _ => (Formula.satisfies_truth_iff ρ).mpr trivial,fun _ h => h⟩
  case mem a b =>
    have hA := (ht (rawSlot a cl.1)).trans (congrArg Subtype.val (rawSlot_eq a cl.1 ρ))
    have hB := (ht (rawSlot b cl.2)).trans (congrArg Subtype.val (rawSlot_eq b cl.2 ρ))
    rw [gh_real_raw_t,edgeAt_truth Z real idx sub read v _ _ _ _ hf hg
      (hA.symm ▸ (a.eval ρ).property) (hB.symm ▸ (b.eval ρ).property),hA,hB,
      Formula.satisfies_mem_iff]
    rfl
  case atom r hr w =>
    have hA := (ht (rawSlot (w 0) (cl 0))).trans (congrArg Subtype.val (rawSlot_eq (w 0) (cl 0) ρ))
    have hB := (ht (rawSlot (w 1) (cl 1))).trans (congrArg Subtype.val (rawSlot_eq (w 1) (cl 1) ρ))
    have eA (x : M.Domain) (hx : M.mem x R) :
        Rt_truth_d E R (edgeAt p.succ q.succ 0 (t (rawSlot (w 0) (cl 0))).succ) (Fin.cases x v) ↔
          Rd_entry_d x ((w 0).eval ρ).val P :=
      by
        have br : M.mem (v (t (rawSlot (w 0) (cl 0)))) R := hA.symm ▸ ((w 0).eval ρ).property
        have rr := edgeAt_truth Z real idx sub read (Fin.cases x v) p.succ q.succ 0
          (t (rawSlot (w 0) (cl 0))).succ
          (by simpa only [Fin.cases_succ] using hf) (by simpa only [Fin.cases_succ] using hg)
          (by simpa only [Fin.cases_zero] using hx) (by simpa only [Fin.cases_succ] using br)
        exact rr.trans (Iff.of_eq (congrArg (fun z => Rd_entry_d x z P) hA))
    have eB (x : M.Domain) (hx : M.mem x R) :
        Rt_truth_d E R (edgeAt p.succ q.succ 0 (t (rawSlot (w 1) (cl 1))).succ) (Fin.cases x v) ↔
          Rd_entry_d x ((w 1).eval ρ).val P :=
      by
        have br : M.mem (v (t (rawSlot (w 1) (cl 1)))) R := hB.symm ▸ ((w 1).eval ρ).property
        have rr := edgeAt_truth Z real idx sub read (Fin.cases x v) p.succ q.succ 0
          (t (rawSlot (w 1) (cl 1))).succ
          (by simpa only [Fin.cases_succ] using hf) (by simpa only [Fin.cases_succ] using hg)
          (by simpa only [Fin.cases_zero] using hx) (by simpa only [Fin.cases_succ] using br)
        exact rr.trans (Iff.of_eq (congrArg (fun z => Rd_entry_d x z P) hB))
    cases r
    · rw [gh_real_raw_t,Formula.satisfies_atom_extensionalEq_iff]
      exact ⟨fun h x => (eA x.val x.property).symm.trans
        (((rtIff_truth _ _ _).mp (h x.val x.property)).trans (eB x.val x.property)),
        fun h x hx => (rtIff_truth _ _ _).mpr ((eA x hx).trans ((h ⟨x,hx⟩).trans (eB x hx).symm))⟩
    · rw [gh_real_raw_t,Formula.satisfies_atom_subset_iff]
      exact ⟨fun h x hx => (eB x.val x.property).mp
        ((rtImp_truth _ _ _).mp (h x.val x.property) ((eA x.val x.property).mpr hx)),
        fun h x hx => (rtImp_truth _ _ _).mpr (fun z => (eB x hx).mpr (h ⟨x,hx⟩ ((eA x hx).mp z)))⟩
  case neg φ ih =>
    exact (not_congr (ih cl p q t v hf hg ρ ht)).trans (Formula.satisfies_neg_iff ..).symm
  case conj φ ψ ih jh =>
    exact (and_congr (ih cl.1 p q t v hf hg ρ ht) (jh cl.2 p q t v hf hg ρ ht)).trans
      (Formula.satisfies_conj_iff ..).symm
  case disj φ ψ ih jh =>
    simp only [gh_real_raw_t,Rt_truth_d,ih cl.1 p q t v hf hg ρ ht,jh cl.2 p q t v hf hg ρ ht,
      Formula.satisfies_disj_iff]
    exact ⟨fun h => (Classical.em (Formula.satisfies ρ φ)).elim Or.inl
      (fun no => .inr (Classical.byContradiction fun no' => h ⟨no,no'⟩)),
      fun h ⟨no,no'⟩ => h.elim no no'⟩
  case imp φ ψ ih jh =>
    exact (rtImp_truth _ _ _).trans ((imp_congr (ih cl.1 p q t v hf hg ρ ht)
      (jh cl.2 p q t v hf hg ρ ht)).trans (Formula.satisfies_imp_iff ..).symm)
  case iff φ ψ ih jh =>
    exact (rtIff_truth _ _ _).trans ((iff_congr (ih cl.1 p q t v hf hg ρ ht)
      (jh cl.2 p q t v hf hg ρ ht)).trans (Formula.satisfies_iff_iff ..).symm)
  case existsE φ ih =>
    rw [gh_real_raw_t,Formula.satisfies_exists_iff]
    have rr (r : L.Domain) := ih cl p.succ q.succ (Fin.cases 0 (Fin.succ ∘ t))
      (Fin.cases r.val v)
      (by simpa only [Fin.cases_succ] using hf) (by simpa only [Fin.cases_succ] using hg)
      (ρ.push r) (Fin.cases rfl (fun i => ht i))
    exact ⟨fun ⟨r,hr,h⟩ => ⟨⟨r,hr⟩,(rr ⟨r,hr⟩).mp h⟩,
      fun ⟨r,h⟩ => ⟨r.val,r.property,(rr r).mpr h⟩⟩
  case forallE φ ih =>
    rw [gh_real_raw_t,Formula.satisfies_forall_iff]
    have rr (r : L.Domain) := ih cl p.succ q.succ (Fin.cases 0 (Fin.succ ∘ t))
      (Fin.cases r.val v)
      (by simpa only [Fin.cases_succ] using hf) (by simpa only [Fin.cases_succ] using hg)
      (ρ.push r) (Fin.cases rfl (fun i => ht i))
    exact ⟨fun h r => (rr r).mp (h r.val r.property),
      fun h r hr => (rr ⟨r,hr⟩).mpr (h ⟨r,hr⟩)⟩

/-- The exact raw existential seed and selected ordinal-definition test
Both are read using just E, a real name a, and the two coding reals. -/
noncomputable def gh_real_seed_od_t (φ : Formula 1 2) (cl : φ.FreeClosed) : Rt_form_m 3 :=
  gh_real_raw_t (.conj (ghSomeSeed_m (.newest : Term 1)) (gh_raw_od_m φ))
    ⟨ghSomeSeed_m_freeClosed _ rfl,gh_raw_od_closed φ cl⟩ 1 2 (fun _ => 0)

set_option maxHeartbeats 700000 in
include real idx sub read in
theorem gh_real_seed_od_truth (hne : ∃ a, M.mem a R)
    (a : (smdl_structure_l J (R := P) hne).Domain)
    (φ : Formula 1 2) (cl : φ.FreeClosed) :
    Rt_truth_d E R (gh_real_seed_od_t φ cl) (fun i => [a.val,f,g].get i) ↔
      Formula.satisfies (⟨fun _ => a,fun _ => a⟩) (ghSomeSeed_m (.newest : Term 1)) ∧
      Formula.satisfies (⟨fun _ => a,fun _ => a⟩) (gh_raw_od_m φ) :=
  (gh_real_raw_truth Z real idx sub read hne _ _ 1 2 _ _ rfl rfl
    ⟨fun _ => a,fun _ => a⟩ (fun _ => rfl)).trans (Formula.satisfies_conj_iff ..)

#print axioms gh_real_raw_truth
#print axioms gh_real_seed_od_truth
end UltimateL.Intro.RankMarker
