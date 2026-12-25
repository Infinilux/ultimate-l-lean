import UltimateL_WoodinSTSmallGraphs
import UltimateL_WoodinSTInnerCardinal

/-! All small injection graphs and their certificates are available.
Tests in the original ambient hereditary fragment therefore read
genuine Hartogs successors of the inner model. The ambient cardinal
η only bounds the tests; it is neither of the two successors sought. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "Kpi" => ZF.models_kpi_l Z

variable {w η H S ξ x T : M.Domain}
   (hw : M.IsOmega w) (card : M.IsCardinal J η) (we : M.mem w η)
   (hh : H_d J η H) (xe : M.mem ξ η) (sub : M.MemberSubset S ξ)
   (fx : M.IsSetFunctionFromTo J x w w) (seed : Seed (M:=M) S x T)

include hw card we hh xe sub fx seed in
theorem gh_st_inner_size_iff (a b : (relativeModel Z T).Domain)
    (ae : M.mem a.val η) (be : M.mem b.val η) :
    GhSTInnerSize Z H T a.val b.val ↔
    (relativeModel Z T).CardinalLessOrEqual
      (kp_pair_l (ZF.modelsKP (la_model_zf_l T Z seed.transitive))) a b := by
  constructor
  · rintro ⟨F,_,inj,t,_,read⟩
    have ft := (la_witness_l T Z.1 F).mpr ⟨t,read⟩
    exact ⟨⟨F,ft⟩,(gh_st_la_injection Z seed.transitive a b _).mpr inj⟩
  rintro ⟨f,inj⟩
  have fi := (gh_st_la_injection Z seed.transitive a b f).mp inj
  exact ⟨f.val,gh_st_hereditary_graph Z hw card we hh ae be fi.1,fi,
    (gh_st_relative_graph Z hw card we hh xe sub fx seed ae be fi.1).mp f.property⟩

include hw card we hh xe sub fx seed in
theorem gh_st_inner_next_of_hartogs (b c : (relativeModel Z T).Domain)
    (be : M.mem b.val η) (ce : M.mem c.val η)
    (hart : (relativeModel Z T).IsHartogsNumber
      (kp_pair_l (ZF.modelsKP (la_model_zf_l T Z seed.transitive))) c b) :
    GhSTInnerNext Z H T b.val c.val := by
  refine ⟨ZF.h_ordinal_l J Z (gh_st_hereditary_limit Z hw card we) hh ce,card.1.mem ce,?_,?_⟩
  · intro yes
    have cb := (gh_st_inner_size_iff Z hw card we hh xe sub fx seed c b ce be).mp yes
    exact KP.mem_irrefl_d K c.val ((hart.2 c hart.1).mpr cb)
  intro a ac
  let a₀ : (relativeModel Z T).Domain := ⟨a,la_transitive_l T Kpi seed.transitive c.property ac⟩
  have ao := hart.1.mem (show (relativeModel Z T).mem a₀ c from ac)
  exact (gh_st_inner_size_iff Z hw card we hh xe sub fx seed a₀ b
    (card.1.transitive _ ce a ac) be).mpr ((hart.2 a₀ ao).mp ac)

include card we in
theorem gh_st_countable_below {c : M.Domain} (oc : M.IsOrdinal c)
    (size : M.CardinalLessOrEqual J c w) : M.mem c η := by
  have small (sub : M.MemberSubset η c) : False := by
    obtain ⟨i,ic⟩ := ZF.exists_inclusionInjection Z J sub
    obtain ⟨f,fw⟩ := size
    exact card.2 _ we (ZF.equinumerous_of_cardinalLessOrEqual Z J
      (ZF.exists_inclusionInjection Z J (card.1.transitive.memberSubset we))
      (ZF.exists_compositionInjection Z J ic fw))
  rcases KP.ordinal_trichotomy_l K oc card.1 with eq|lt|gt
  · exact (small (eq.symm ▸ (show M.MemberSubset η η from fun _ => id))).elim
  · exact lt
  exact (small (oc.transitive.memberSubset gt)).elim

#print axioms gh_st_inner_size_iff
#print axioms gh_st_inner_next_of_hartogs
#print axioms gh_st_countable_below
end UltimateL.Intro.RankMarker
