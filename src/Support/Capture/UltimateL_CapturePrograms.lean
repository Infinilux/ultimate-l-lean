import UltimateL_CaptureLoader

namespace UltimateL.CaptureModel


open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω A W c R E n F r i j b d y z f g q t l m G S B X Y T : M.Domain}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

variable (Z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP Z)

variable {a : Nat}

include Z in
theorem template_defined (L : Idf_base_m I) (tr : M.TransitiveSet L.X)
    (pred : Spred_d I c L.X W L.R) (φ : Form a) :
    L.defines (fun v => Sat M rd(W) L.X φ v) := by
  intro n F old s v ok
  exact append_form I Z L.omega tr pred L.space old.program φ v ok.1 (fun i => (ok.2.2.2 i).1)

include Z in
/-- Reflection for a three-slot predicate calling an arbitrary internal
program. The inner variable and both parameters use slots distinct
from the two input slots of the original program. -/
theorem internal_reflect (L : Idf_base_m I)
    (pred : Spred_d I c L.X W L.R) (ex : InternalElem I L.ω L.X W X)
    {P : (Fin 3 → M.Domain) → Prop} (read : L.defines P)
    (yx : M.mem y X) (zx : M.mem z X)
    (existsWitness : ∃ w, M.mem w L.X ∧ P (edgeArgs w y z)) :
    ∃ w, M.mem w X ∧ P (edgeArgs w y z) := by
  obtain ⟨d,S,sub,el⟩ := ex.fixed I Z.1 pred
  obtain ⟨C,hC⟩ := scode_exists_l I Z L.omega
  obtain ⟨i,j,k,iw,jw,ij,kw,pi,qi,hij,hjk⟩ := idf_slots_l Z L.omega L.left L.right
  obtain ⟨s,ks,sw⟩ := L.omega.1.2 k kw
  have wo := L.omega.isOrdinal (ZF.modelsKP Z)
  have diff {a b} (ab : M.mem a b) : b ≠ a :=
    fun e => KP.mem_irrefl_d (ZF.modelsKP Z) a (e ▸ ab)
  have ik := (wo.mem kw).transitive j hjk i hij
  have more (t) (ti : M.mem t i) := (wo.mem jw).transitive i hij t ti
  have up (t) (ti : M.mem t i) := (wo.mem kw).transitive i ik t ti
  have ins (t) (tk : M.mem t k) := (ks t).mpr (.inl tk)
  have ok : L.slots s (edgeArgs i j k) :=
    ⟨sw,ins _ (up _ pi),ins _ (up _ qi),
      Fin.cases ⟨ins _ ik,diff pi,diff qi⟩ (Fin.cases
        ⟨ins _ hjk,diff (more _ pi),diff (more _ qi)⟩
        (fun _ => ⟨ks.predecessor_mem,diff (up _ pi),diff (up _ qi)⟩))⟩
  obtain ⟨n,F,r,add,eval⟩ := read L.start_l ok
  obtain ⟨a,pair⟩ := I.total F r
  have code : Sformula_d I L.ω a n F r := ⟨pair,add.program,add.root⟩
  obtain ⟨h,hn,vals⟩ := ZF.exists_constantFunction Z I (source := L.ω) yx
  obtain ⟨f,upd,fn⟩ := senv_update_exists_l I Z hn kw zx
  have jy := (unchanged_slot I upd (diff hjk).symm).mp ((vals j y).mpr ⟨jw,rfl⟩)
  have kz := (upd.2 k z).mpr (.inl ⟨rfl,rfl⟩)
  have test {w g} (wa : M.mem w L.X) (ug : Senv_update_d I f i w g) :
      Satisfies_d I L.ω c a g ↔ P (edgeArgs w y z) := by
    have ge := (L.space g).mpr (ug.function_l I (fn.mono_target_l I sub.subset) iw wa)
    refine (satisfies_decode_l I Z.1 pred.1 code L.space).trans (eval g ge _ ?_)
    exact Fin.cases ((ug.2 i w).mpr (.inl ⟨rfl,rfl⟩)) (Fin.cases
      ((unchanged_slot I ug ij.symm).mp jy) (fun _ => (unchanged_slot I ug (diff ik)).mp kz))
  obtain ⟨w,wa,hit⟩ := existsWitness
  obtain ⟨g,ug,_⟩ := senv_update_exists_l I Z (fn.mono_target_l I sub.subset) iw wa
  obtain ⟨w',g',wx,ug',yes⟩ := stv_of_selem_l I Z L.omega sub hC el a i f
    ((hC a).mpr ⟨n,F,r,code⟩) iw fn ⟨w,g,wa,ug,(test wa ug).mpr hit⟩
  exact ⟨w',wx,(test (sub.subset w' wx) ug').mp yes⟩

/-- The edge test inside the ambient rank. -/
theorem edge_defined (L : Idf_base_m J) (tr : M.TransitiveSet L.X)
    (pred : Spred_d J c L.X W L.R) :
    L.defines (fun v : Fin 3 → M.Domain => M.PairMember J (v 1) (v 0) (v 2)) := by
  apply (template_defined J Z L tr pred edgeF).congr_l
  intro v hv
  have eq : v = edgeArgs (v 0) (v 1) (v 2) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun i => by
      have h : i = 0 := Subsingleton.elim _ _
      subst i
      rfl)) i
  exact (congrArg (fun w => Sat M rd(W) L.X edgeF w) eq).to_iff.trans
    (edgeSat (ZF.modelsKP Z) tr (hv 1) (hv 2) (hv 0))

def Slice (A : M.Domain) (P : M.Domain → M.Domain → Prop) (w g D : M.Domain) : Prop :=
  ∀ p, M.mem p A → (M.mem p w ↔ M.mem p D ∧
    ∃ t, M.mem t A ∧ ∃ y, M.mem y A ∧ ∃ q, M.mem q A ∧
      KPair_d M p t y ∧ Rd_entry_d t q g ∧ P y q)

/-- A bounded graph slice with a possibly nonstandard query. -/
theorem slice_defined (L : Idf_base_m J) (tr : M.TransitiveSet L.X)
    (pred : Spred_d J c L.X W L.R) {P : M.Domain → M.Domain → Prop} (read : L.reads P) :
    L.defines (fun v : Fin 3 → M.Domain => Slice L.X P (v 0) (v 1) (v 2)) := by
  have lhs := template_defined J Z L tr pred (.mem 0 1 : Form 4)
  have inside := template_defined J Z L tr pred (.mem 0 3 : Form 4)
  have pair : L.defines (fun v : Fin 7 → M.Domain => KPair_d M (v 3) (v 2) (v 1)) :=
    (template_defined J Z L tr pred (.ordered 3 2 1 : Form 7)).congr_l
      (fun v hv => sat_ordered tr v 3 2 1 (hv 3))
  have edge := (edge_defined Z L tr pred).rename_l
    (push (0 : Fin 7) (push 2 (fun _ : Fin 1 => 5)))
  have test := pair.and_l Z (edge.and_l Z (read.call_l Z 1 0))
  have body := ((test.ex_l Z).ex_l Z).ex_l Z
  exact (lhs.iff_l Z (inside.and_l Z body)).all_l Z


/-- Separate the slice externally in M, use the rank bound to place
it in L.X and then use full internal elementarity to find it in X. -/
theorem slice_mem (L : Idf_base_m J) (pred : Spred_d J c L.X W L.R)
    {θ D : M.Domain} (rank : V_d J θ L.X) (ex : InternalElem J L.ω L.X W X)
    {P : M.Domain → M.Domain → Prop} (read : L.reads P)
    (gx : M.mem g X) (dx : M.mem D X) :
    ∃ w, M.mem w X ∧ Slice L.X P w g D := by
  have tr := v_transitive_l J rank
  obtain ⟨_,_,sx,_⟩ := ex.fixed J Z.1 pred
  have defn := slice_defined Z L tr pred read
  obtain ⟨Q,_,_,eq⟩ := Idf_base_m.defines.relation_l Z (P := P)
    (read.call_l Z (0 : Fin 2) 1)
  let A := L.X
  obtainₛ w, spec := ⟪p ∈ D | ∃ t ∈ A, ∃ y ∈ A, ∃ q ∈ A,
    kpair_sat_l(p,t,y) ∧ rd_entry0_sat_l(t,q,g) ∧ Formula.satisfies_orderedPairMem_iff(y,q,Q)⟫ using J
  have wa := v_subset_mem_l J rank (sx.subset D dx) (fun p h => ((spec p).mp h).1)
  refine internal_reflect J Z L pred ex defn gx dx ⟨w,wa,?_⟩
  intro p _
  change M.mem p w ↔ M.mem p D ∧ ∃ t, M.mem t A ∧ ∃ y, M.mem y A ∧
    ∃ q, M.mem q A ∧ KPair_d M p t y ∧ Rd_entry_d t q g ∧ P y q
  rw [spec]
  apply and_congr Iff.rfl
  apply exists_congr
  intro t
  apply and_congr Iff.rfl
  apply exists_congr
  intro y
  apply and_congr_right
  intro ya
  apply exists_congr
  intro q
  apply and_congr_right
  intro qa
  exact and_congr Iff.rfl (and_congr Iff.rfl (eq y q ya qa))

end UltimateL.CaptureModel
