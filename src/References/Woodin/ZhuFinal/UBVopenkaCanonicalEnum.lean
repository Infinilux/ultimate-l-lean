import UBVopenkaCodeBound
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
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

set_predicate VpEnumCandidate / vpEnumCandidate_m (S X q a f) in M using Z.1,J :=
  ⟪Formula.satisfies_isOrdinal_iff(a) ∧
    Formula.satisfies_isBijectionFromTo_iff(f,a,X) ∧ ob_eval_sat_l(q,S,f)⟫
set_predicate VpCanonicalEnum / vpCanonicalEnum_m (S X q a f) in M using Z.1,J,Z :=
  ⟪VpEnumCandidate(S,X,q,a,f) ∧
    ∀ r ∈ q,¬ ∃ b g,VpEnumCandidate(S,X,r,b,g)⟫

theorem vp_enum_candidate {X : M.Domain} (hh : Hb_d S X) :
    ∃ q a f,VpEnumCandidate Z S X q a f := by
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  let X' : (N).Domain := ⟨X,hh⟩
  let I := kp_pair_l (ZF.modelsKP W)
  obtain ⟨a,card,eq⟩ := ZFC.cardinal_rep_l I (hb_model_zfc_l Z S) X'
  obtain ⟨f,ff⟩ := eq
  have fo : M.IsOrdinal a.val := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp card.1
  have fn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ff.1.1
  have inj : M.IsSetInjectionFromTo J f.val a.val X := by
    refine ⟨fn,?_⟩
    intro p q r pr qr
    obtain ⟨p',r',pr',ep,er⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full pr
    obtain ⟨q',r'',qr',eqQ,eqR⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full qr
    have same := e.inj (er.trans eqR.symm)
    subst r''
    exact ep.symm.trans ((congrArg e.map (ff.1.2 p' q' r' pr' qr')).trans eqQ)
  have onto : M.IsSetSurjectiveOnto J f.val a.val X := by
    intro y yX
    obtain ⟨y',y'X,ey⟩ := (e.full X' y).mp yX
    obtain ⟨x,xA,xy⟩ := ff.2 y' y'X
    exact ⟨x.val,xA,show Rd_entry_d x.val y f.val from ey ▸
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 x y' f).mp xy⟩
  obtain ⟨q,code⟩ := (ob_code_l J Z).mp (oa_bracket_l.mp (ha_oa_l f.property))
  exact ⟨q,a.val,f.val,fo,⟨inj,onto⟩,code⟩

/-- Canonical enumeration independent of the choice of a generator of
a relative constructibility degree: least OD[S] code of a genuine
ordinal-indexed bijection, in the actual model itself. -/
theorem vp_canonical_enum {X : M.Domain} (hh : Hb_d S X) :
    ∃ q a f,VpCanonicalEnum Z S X q a f := by
  obtain ⟨q,a,f,first⟩ := vp_enum_candidate Z S hh
  have oq : M.IsOrdinal q := first.2.2.elim fun _ h => od_eval_ordinal_l J Z h.1
  let φ : UnarySchema 2 := ⟨closedₛ .existsE (.existsE
    (vpEnumCandidate_m (.bound 3) (.bound 4) (.bound 2) (.bound 1) .newest))⟩
  let ρ : Env M 2 := ⟨fun i=>[S,X].get i,fun _=>S⟩
  have read r : φ.denote ρ r ↔ ∃ b g,VpEnumCandidate Z S X r b g := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,vpEnumCandidate_sat_l Z]
    rfl
  obtain ⟨r,_,rr,least⟩ := ZF.ordinal_min_l Z φ ρ oq ((read q).mpr ⟨a,f,first⟩)
  obtain ⟨b,g,bg⟩ := (read r).mp rr
  exact ⟨r,b,g,bg,fun u ur hu => least u ur ((read u).mpr hu)⟩

theorem vp_canonical_enum_unique {X q a f r b g : M.Domain}
    (c : VpCanonicalEnum Z S X q a f) (d : VpCanonicalEnum Z S X r b g) :
    q=r ∧ a=b ∧ f=g := by
  have oq : M.IsOrdinal q := c.1.2.2.elim fun _ h => od_eval_ordinal_l J Z h.1
  have or : M.IsOrdinal r := d.1.2.2.elim fun _ h => od_eval_ordinal_l J Z h.1
  have qr : q=r := by
    rcases KP.ordinal_trichotomy_l K oq or with eq|lt|gt
    · exact eq
    · exact (d.2 q lt ⟨a,f,c.1⟩).elim
    · exact (c.2 r gt ⟨b,g,d.1⟩).elim
  subst r
  have fg := ob_eval_unique_l J Z c.1.2.2 d.1.2.2
  subst g
  have ab : a=b := Z.1.eq_of_same_members _ _ fun x =>
    (c.1.2.1.1.1.2.1 x).trans (d.1.2.1.1.1.2.1 x).symm
  exact ⟨rfl,ab,rfl⟩

theorem vp_canonical_enum_small {X κ μ : M.Domain} (hh : Hb_d S X)
    (card : M.IsCardinal J κ) (small : M.mem μ κ)
    (sz : M.CardinalLessOrEqual J X μ) :
    ∃ q a f,VpCanonicalEnum Z S X q a f ∧ M.mem a κ := by
  obtain ⟨q,a,f,code⟩ := vp_canonical_enum Z S hh
  exact ⟨q,a,f,code,vp_ordinal_index_below Z card small sz code.1.1
    ((show M.Equinumerous J a X from ⟨f,code.1.2.1⟩).symm Z J)⟩

#print axioms vp_canonical_enum
#print axioms vp_canonical_enum_unique
#print axioms vp_canonical_enum_small
end UltimateL.HODSeat.RelativeDegree.Vopenka
