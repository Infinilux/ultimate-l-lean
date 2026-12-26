import UBDerivedVopenkaIndexedGeneric
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "N" => hb_model_l Z S
local_alias "W" => hb_model_zf_l Z S
set_option maxHeartbeats 2000000

set_predicate VpSmallOrdinalIndex / vpSmallOrdinalIndex_m (S A a) in M using Z,Z.1,J :=
  ⟪∃ C q f,VpCarrier(S,A,C) ∧ VpCanonicalEnum(S,C,q,a,f)⟫

theorem vp_small_ordinal_index_unique {A a b : M.Domain}
    (u : VpSmallOrdinalIndex Z S A a) (v : VpSmallOrdinalIndex Z S A b) : a=b := by
  obtain ⟨C,q,f,car,ce⟩ := u
  obtain ⟨D,r,g,car',ce'⟩ := v
  have CD := Z.1.eq_of_same_members C D fun x=>(car x).trans (car' x).symm
  subst D
  exact (vp_canonical_enum_unique Z S ce ce').2.1

/-- A genuinely HOD-internal small forcing adds any prescribed member
of a countable OD set. All members are served by the same ordinal
carrier, order and digit table. The bound is canonical, making it
available for the Prikry master function before a generic is chosen. -/
theorem vp_small_ordinal_forcing {w R A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sub : M.MemberSubset A R) (od : Ob_d S A)
    (enum : ∃ E,M.IsSetFunctionFromTo J E w A∧M.IsSetSurjectiveOnto J E w A) :
    ∃ a l b U h,∃ (ha : M.IsOrdinal a) (hl : Hb_d S l) (hb : Hb_d S b),
      Hb_d S U ∧ VpSmallOrdinalIndex Z S A a ∧
      Fn0_d w a h ∧ M.IsSetSurjectiveOnto J h w a ∧
      (∀ p,M.mem p U→∃ i k,M.mem i a ∧ KPair_d M p i k) ∧
      let a' : (N).Domain := ⟨a,ha_ordinal_l Z false S ha⟩
      let l' : (N).Domain := ⟨l,hl⟩
      let b' : (N).Domain := ⟨b,hb⟩
      Cond_order_d N a' l' b' ∧ ∀ x,M.mem x A→
        ∃ H,M.MemberSubset H a ∧
          Generic_d N a' l' b' (fun q=>M.mem q.val H) ∧
          ∀ k,M.mem k x ↔ ∃ i,M.mem i H ∧ Rd_entry_d i k U := by
  obtain ⟨C,car⟩ := vp_carrier_exists Z S A
  obtain ⟨q,a,f,ce⟩ := vp_canonical_enum Z S (vp_carrier_hod Z od car)
  obtain ⟨E,ef,eo⟩ := enum
  obtain ⟨h,hf,ho⟩ := vp_countable_enum Z S real ad dc ef eo car ce
  obtain ⟨L,law⟩ := vp_order_exists Z S A C
  obtain ⟨z,O,empty,bottom⟩ := vp_empty_code Z S A
  obtain ⟨T,name⟩ := vp_name_exists Z S A C w
  obtain ⟨l,b,U,lh,bh,uh,ba,bz,rows,digits,typed⟩ :=
    vp_hod_ordinal_rows Z S od car ce law ((car z).mpr ⟨O,bottom⟩) name real.1
  refine ⟨a,l,b,U,h,ce.1.1,lh,bh,uh,⟨C,q,f,car,ce⟩,hf,ho,?_,?_,?_⟩
  · intro p pu
    obtain ⟨i,k,pair⟩ := typed p pu
    obtain ⟨j,ij,jk⟩ := (digits i k).mp ⟨p,pair,pu⟩
    exact ⟨i,k,ce.1.2.1.1.1.input_mem_of_pairMember ij,pair⟩
  · exact (hod_order_read Z S).mpr (vp_ordinal_rows_order Z ce.1.2.1 bz rows (vp_order_valid Z car law bottom empty))
  · intro x xa
    exact (vp_indexed_point_generic Z S real sub od xa car ce law bottom empty name lh bh bz rows digits).2

#print axioms vp_small_ordinal_index_unique
#print axioms vp_small_ordinal_forcing
end UltimateL.HODSeat.RelativeDegree.Vopenka
