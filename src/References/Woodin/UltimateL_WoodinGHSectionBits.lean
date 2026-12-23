import UltimateL_WoodinGHSectionRival

/-! Three truth masks on an internally finite set of coordinates.
They live in the fixed support even when the witness does not. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable {N W' Sx Sy Hy Hx θ I cy cx : M.Domain}

section
variable (ext : Extensional M)
set_predicate GhSectionBits / ghSectionBits_m (I z p q r t) in M using ext :=
  ⟪∀ l ∈ I, ∀ a, rd_entry0_sat_l(l,a,z) →
    ((l ∈ p ↔ a ∈ t) ∧ (l ∈ q ↔ t ∈ a) ∧
     (l ∈ r ↔ Formula.satisfies_extensionalEq_iff_eq(a,t)))⟫
end

def GhSectionMatch (I z v t : M.Domain) : Prop :=
  ∀ l, M.mem l I → ∀ a, Rd_entry_d l a z →
    (M.mem a t ↔ M.mem a v) ∧ (M.mem t a ↔ M.mem v a) ∧ (a = t ↔ a = v)

include Z in
theorem gh_section_masks (fn : M.IsSetFunctionFromTo J z w W) (I v : M.Domain) :
    ∃ p q r, M.MemberSubset p I ∧ M.MemberSubset q I ∧ M.MemberSubset r I ∧
      GhSectionBits (M:=M) I z p q r v := by
  obtainₛ p,lp := ⟪l ∈ I | ∃ a, rd_entry0_sat_l(l,a,z) ∧ a ∈ v⟫
  obtainₛ q,lq := ⟪l ∈ I | ∃ a, rd_entry0_sat_l(l,a,z) ∧ v ∈ a⟫
  obtainₛ r,lr := ⟪l ∈ I | rd_entry0_sat_l(l,v,z)⟫
  refine ⟨p,q,r,fun l h => ((lp l).mp h).1,fun l h => ((lq l).mp h).1,
    fun l h => ((lr l).mp h).1,?_⟩
  intro l li a la
  rw [lp,lq,lr,and_iff_right li,and_iff_right li,and_iff_right li]
  refine ⟨⟨?_,fun av => ⟨a,la,av⟩⟩,⟨?_,fun va => ⟨a,la,va⟩⟩,
    ⟨fun lv => fn.1.2 l a v la lv,fun eq => eq ▸ la⟩⟩
  · rintro ⟨u,lu,uv⟩
    exact (fn.1.2 l u a lu la) ▸ uv
  rintro ⟨u,lu,vu⟩
  exact (fn.1.2 l u a lu la) ▸ vu

include Z in
set_option maxHeartbeats 2900000 in
theorem gh_section_bits_old (map : GhHullMap Z w N C Y h) (tn : M.TransitiveSet N)
    (bz : Rd_entry_d b z h) (ic : M.mem I C) (pc : M.mem p C) (qc : M.mem q C)
    (rc : M.mem r C) (W : M.Domain) :
    GhSectionOld (M:=M) Y N h W (GhSectionBits (M:=M) I z p q r) := by
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w Y N h from map.2.2.2.2)).1
  have by' := fn.input_mem_of_pairMember bz
  have zn := fn.output_mem_of_pairMember bz
  have incl := map.2.2.1
  have keep := map.2.2.2.1
  have into a (ac : M.mem a C) := fn.output_mem_of_pairMember (keep a ac)
  let m : Nonempty {t // M.mem t Y} := ⟨⟨b,by'⟩⟩
  let n : Nonempty {t // M.mem t N} := ⟨⟨z,zn⟩⟩
  let η : Env (rt_model_l Y m) 5 :=
    ⟨fun i => [⟨I,incl _ ic⟩,⟨b,by'⟩,⟨p,incl _ pc⟩,⟨q,incl _ qc⟩,⟨r,incl _ rc⟩].get i,
      fun _ => ⟨b,by'⟩⟩
  let ρ : Env (rt_model_l N n) 5 :=
    ⟨fun i => [⟨I,into _ ic⟩,⟨z,zn⟩,⟨p,into _ pc⟩,⟨q,into _ qc⟩,⟨r,into _ rc⟩].get i,
      fun _ => ⟨z,zn⟩⟩
  let ψ : Formula 1 6 := ghSectionBits_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) .newest
  refine ⟨m,n,5,ψ,ghSectionBits_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,η,ρ,
    Fin.cases (keep _ ic) (Fin.cases bz (Fin.cases (keep _ pc)
      (Fin.cases (keep _ qc) (Fin.cases (keep _ rc) (fun i => i.elim0))))),?_⟩
  intro t _
  refine (ghSectionBits_sat_l (rt_model_ext_l Z.1 tn n) (ρ.push t)
    (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest).trans ?_
  let Z₀ : (rt_model_l N n).Domain := ⟨z,zn⟩
  constructor
  · intro yes l li a la
    have bound := rd_entry_transitive_l tn zn la
    let d : (rt_model_l N n).Domain := ⟨l,bound.1⟩
    let u : (rt_model_l N n).Domain := ⟨a,bound.2⟩
    obtain ⟨left,right,eq⟩ := yes d li u ((rt_entry_l tn n Z.1 d u Z₀).mpr la)
    exact ⟨left,right,eq.trans ⟨congrArg Subtype.val,fun e => Subtype.ext e⟩⟩
  intro yes l li a la
  obtain ⟨left,right,eq⟩ := yes l.val li a.val ((rt_entry_l tn n Z.1 l a Z₀).mp la)
  exact ⟨left,right,eq.trans ⟨fun e => Subtype.ext e,congrArg Subtype.val⟩⟩

include hw in
theorem gh_section_finite_old (map : GhHullMap Z w N C Y h) (tn : M.TransitiveSet N)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (wc : M.mem w C)
    (bz : Rd_entry_d b z h) (fn : M.IsSetFunctionFromTo J z w W)
    (fin : Finite_d J w I) (sub : M.MemberSubset I w) (v : M.Domain) :
    GhSectionOld (M:=M) Y N h W (GhSectionMatch (M:=M) I z v) := by
  obtain ⟨p,q,r,pi,qi,ri,mask⟩ := gh_section_masks Z fn I v
  have inc : M.MemberSubset I C := fun i ii => tc w wc i (sub i ii)
  have mem t (st : M.MemberSubset t I) := rd_finite_mem_l Z hw rc wc
    (ZF.finite_subset_l J Z fin st) (fun i it => inc i (st i it))
  obtain ⟨a,d,n,φ,cl,η,ρ,args,read⟩ := gh_section_bits_old Z map tn bz
    (rd_finite_mem_l Z hw rc wc fin inc) (mem p pi) (mem q qi) (mem r ri) W
  refine ⟨a,d,n,φ,cl,η,ρ,args,fun t tw => (read t tw).trans ?_⟩
  constructor
  · intro h i ii x ix
    obtain ⟨l,r,e⟩ := h i ii x ix
    obtain ⟨l',r',e'⟩ := mask i ii x ix
    exact ⟨l.symm.trans l',r.symm.trans r',e.symm.trans e'⟩
  intro h i ii x ix
  obtain ⟨l,r,e⟩ := h i ii x ix
  obtain ⟨l',r',e'⟩ := mask i ii x ix
  exact ⟨l'.trans l.symm,r'.trans r.symm,e'.trans e.symm⟩

#print axioms gh_section_masks
#print axioms gh_section_bits_old
#print axioms gh_section_finite_old
end UltimateL.Intro.RankMarker
