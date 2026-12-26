import UltimateL_WoodinGHWoodinWideLeafAbsolute
import UltimateL_WoodinGHWoodinWideLeftAbsolute
import UltimateL_WoodinGHWoodinODUnion
import UltimateL_WoodinGHWoodinProductFrame

/-! An OD(p) relative-continuous graph, even one whose domain contains
reals not in the ground and which need not be an element of HOD(p),
admits actual HOD(p) pullbacks of wide codes on its domain.

The modulus is deliberately *not* required to lie in HOD(p). The set
of all pairs of finite basic cylinders valid on the graph is OD(p)
and hereditary because all finite words are in HOD(p). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

set_predicate GhWoodinRelativeCover / ghWoodinRelativeCover_m (S T C) in M using Z.1, J :=
  ⟪Formula.satisfies_isRelation_iff(C) ∧ ∀ s t, rd_entry0_sat_l(s,t,C) ↔
    s∈S ∧ t∈S ∧ ∀ x y, rd_entry0_sat_l(x,y,T) → t ⊆ x → s ⊆ y⟫

theorem gh_woodin_relative_cover {w S p T : M.Domain} (hw : M.IsOmega w)
    (words : Fseq_space_d J w w S) (old : Ob_d p T) :
    ∃ C, Hb_d p C ∧ GhWoodinRelativeCover Z S T C := by
  obtainₛ C,rel,law := ⟪s,t ∈ S | ∀ x y, rd_entry0_sat_l(x,y,T) → t ⊆ x → s ⊆ y⟫ using J
  have cv : GhWoodinRelativeCover Z S T C := ⟨rel.1,law⟩
  have hs := gh_wide_fseq_hod Z hw words p
  let φ : UnarySchema 2 := ⟨closedₛ ghWoodinRelativeCover_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [S,T].get i,fun _ => p⟩
  have od : Ob_d p C := by
    apply ob_closed_l Z p φ ρ (Fin.cases (oa_bracket_l.mp (ha_oa_l hs)) (Fin.cases old (fun i => i.elim0)))
    intro A
    have view : φ.denote ρ A ↔ GhWoodinRelativeCover Z S T A := by
      simp only [φ,schema_eval,ghWoodinRelativeCover_sat_l Z]
      rfl
    exact view.trans ⟨fun h => h.1.eq_of_pairMember_iff Z.1 cv.1 (fun s t => (h.2 s t).trans (cv.2 s t).symm),
      fun e => e.symm ▸ cv⟩
  refine ⟨C,ha_of_members_l Z (oa_bracket_l.mpr od) (fun u uc => ?_),cv⟩
  obtain ⟨s,t,k⟩ := rel.1 u uc
  obtain ⟨ss,ts,_⟩ := (law s t).mp ⟨u,k,uc⟩
  exact ha_kpair_l Z (ha_trans_l hs ss) (ha_trans_l hs ts) k

theorem gh_woodin_full_cylinder_pull {N : Structure.{0}} (V : N.Models ZF) (e : FullMap N M)
    {w S C c : N.Domain} (hw : N.IsOmega w) (wo : M.IsOmega (e.map w))
    (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP V)) w w S) (code : GhWideCode V w S c) :
    ∃ d, GhWideCode V w S d ∧ ∀ x y,
      (∀ s, M.mem s (e.map S) → (M.MemberSubset s y ↔ ∃ t,M.mem t (e.map S) ∧ Rd_entry_d s t (e.map C) ∧ M.MemberSubset t x)) →
      (GhWideCodeRead Z (e.map w) (e.map S) (e.map d) x ↔ GhWideCodeRead Z (e.map w) (e.map S) (e.map c) y) := by
  let I := kp_pair_l (ZF.modelsKP V)
  obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection V I (show N.MemberSubset w w from fun _ h => h)
  obtain ⟨ν,D,E,_,_,ov,ds,Ei,bc,_,_,_⟩ := gh_wide_pair_left_certificate V hw fs (fn0_of_function_l (ZF.modelsKP V) ff.1) code
  obtain ⟨d,sub,dc⟩ := gh_wide_subst_exists I V hw ds Ei (C:=C) bc
  have sub' := gh_wide_subst_image Z V e hw wo ds Ei bc sub
  have ds' := image_fseq_l V Z e.map e.inj e.full hw wo ds
  have ei' := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full Ei
  have ov' := (KP.kp_ord_image_l (ZF.modelsKP V) K e.map e.inj e.full).mp ov
  have up {a : N.Domain} (b : Bcode_d I w D S a) : Bcode_d J (e.map w) (e.map D) (e.map S) (e.map a) := by
    obtain ⟨t,r,l,h,p,v⟩ := b
    exact ⟨_,_,_,_,gh_wide_pack_up Z V e p,gh_wide_btree_up Z V e hw wo ds v⟩
  have bc' := up bc
  have dc' := up dc
  refine ⟨d,⟨ν,D,ov,ds,dc⟩,fun x y cover => ?_⟩
  exact (gh_wide_code_read_iff Z dc' ⟨_,_,ov',ds',dc'⟩).trans
    ((gh_wide_subst_correct J Z wo ds' ei' cover bc' sub').trans (gh_wide_code_read_iff Z bc' ⟨_,_,ov',ds',bc'⟩).symm)

theorem gh_woodin_relative_continuous_pull {w S p T c : M.Domain} (hw : M.IsOmega w)
    (words : Fseq_space_d J w w S) (ot : Ob_d p T) (hc : Hb_d p c) (valid : GhWideCode Z w S c)
    (cont : ∀ x y, Rd_entry_d x y T → ∀ s, M.mem s S → M.MemberSubset s y →
      ∃ t,M.mem t S ∧ M.MemberSubset t x ∧ ∀ u v, Rd_entry_d u v T → M.MemberSubset t u → M.MemberSubset s v) :
    ∃ d,Hb_d p d ∧ GhWideCode Z w S d ∧ ∀ x y,Rd_entry_d x y T →
      (GhWideCodeRead Z w S d x ↔ GhWideCodeRead Z w S c y) := by
  let N := hb_model_l Z p
  let V := hb_model_zf_l Z p
  let e := rowMap Z p
  obtain ⟨v,vw⟩ := ZF.exists_omega V
  have wo := image_omega_kp_l e.map e.inj e.full V K vw
  obtain rfl : e.map v=w := wo.eq_l Z.1 hw
  obtain ⟨A,fs⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP V)) V vw v
  have fs' := image_fseq_l V Z e.map e.inj e.full vw wo fs
  obtain rfl : e.map A=S := Z.1.eq_of_same_members _ _ fun s => (fs' s).trans (words s).symm
  have onto a (o : M.IsOrdinal a) : ∃ b,e.map b=a := ⟨⟨a,ha_ordinal_l Z false p o⟩,rfl⟩
  let ci : N.Domain := ⟨c,hc⟩
  have cv := (gh_wide_code_absolute Z V e (S:=A) (c:=ci) vw wo onto).mpr valid
  obtain ⟨C,cc,chart⟩ := gh_woodin_relative_cover Z wo fs' ot
  let C' : N.Domain := ⟨C,cc⟩
  obtain ⟨d,dc,read⟩ := gh_woodin_full_cylinder_pull Z V e (C:=C') vw wo fs cv
  refine ⟨d.val,d.property,(gh_wide_code_absolute Z V e vw wo onto).mp dc,fun x y xy => read x y fun s ss => ⟨?_,?_⟩⟩
  · intro sy
    obtain ⟨t,ts,tx,local'⟩ := cont x y xy s ss sy
    exact ⟨t,ts,(chart.2 s t).mpr ⟨ss,ts,local'⟩,tx⟩
  · rintro ⟨t,_,st,tx⟩
    exact ((chart.2 s t).mp st).2.2 x y xy tx

#print axioms gh_woodin_relative_cover
#print axioms gh_woodin_full_cylinder_pull
#print axioms gh_woodin_relative_continuous_pull
end UltimateL.Intro.RankMarker
