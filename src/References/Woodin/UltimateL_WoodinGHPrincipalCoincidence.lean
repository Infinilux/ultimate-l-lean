import UltimateL_WoodinGHPrincipalThreshold

/-! Replace the existential common model by the principal parameter
of the actual point. Keep the existence of a first failure explicit. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

variable (gap : GhIndexedGap Z w R θ I x f g)
    (point : GhPrincipalPoint Z R θ I x A S)

include gap point in
theorem gh_coincidence_iff_principal_and_failure :
    GhExitModelCoincidence Z w R θ x f g ↔
      GhPresented Z w R θ A ∧ ∃ η, M.IsOrdinal η ∧ ¬ GhUnionClosed Z w R θ η := by
  constructor
  · rintro ⟨k,ko,_,fail,B,T,C,_,br,bp,t,cr,yes,_,v,eq,_⟩
    have root := gh_actual_named_original_root Z gap.real gap.dc gap.theta br t gap.xr
      gap.idx cr ((eq C).mpr (v.contains_left Z)) decode decode_closed yes
    exact ⟨gh_presented_down Z gap.real gap.ad gap.dc gap.theta gap.finite bp
      ((point.2.2.2 B T br t).1.mp root),k,ko,fail⟩
  rintro ⟨ap,η,ord,fail⟩
  obtain ⟨k,ko,_,bad,early⟩ := gh_first_union Z ord fail
  have self := (point.2.2.2 A S point.1 point.2.1).1.mp point.2.2.1
  obtain ⟨C,cr,cs,yes,np⟩ :=
    gh_point_forces_nonpresented_in_seed Z gap point point.1 point.2.1 self
  obtain ⟨T,t⟩ := seed_exists Z C R
  have up (z : M.Domain) : La_d T z → La_d S z :=
    gh_real_seed_monotone_param Z point.2.1 cs t
  have down U V (ur : M.MemberSubset U R) (v : Seed (M:=M) U R V)
      (nu : ¬ GhPresented Z w R θ U) (z : M.Domain) : La_d S z → La_d V z := by
    have red := (gh_principal_exact_threshold Z gap point ap ur v).mpr
      ⟨U,ur,v.contains_left Z,nu⟩
    exact gh_real_seed_monotone_param Z v ((point.2.2.2 U V ur v).2.1.mp red) point.2.1
  refine ⟨k,ko,early,bad,A,S,C,T,point.1,ap,point.2.1,cr,yes,np,t,
    fun z => ⟨down C T cr t np z,up z⟩,?_,down,?_⟩
  · intro U V levels nu v z
    have ut := gh_exit_union_in_every_omitted_seed Z gap.real gap.ad gap.dc gap.theta
      gap.finite gap.minimum ko early bad cr t np levels
    obtain ⟨_,_,law⟩ := levels
    exact ⟨down U V (fun y h => ((law y).mp h).1) v nu z,
      gh_real_seed_monotone_param Z point.2.1 (up U ut) v⟩
  intro U V pres v z
  have ur : M.MemberSubset U R := by
    obtain ⟨_,_,_,_,_,_,read⟩ := pres
    exact fun y h => ((read y).mp h).1
  have lt := gh_wadge_strict_of_not_reverse Z gap.real gap.finite
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) ur cr
    (fun le => np (gh_presented_down Z gap.real gap.ad gap.dc gap.theta gap.finite pres le))
  have ut := gh_real_set_in_seed_of_signed Z gap.real gap.finite t ur
    ((gh_signed_iff_either_reduces Z gap.real gap.finite ur).mpr (.inl lt.1))
  exact gh_real_seed_monotone_param Z point.2.1 (up U ut) v

include gap point in
theorem gh_above_tests_of_unpresented_principal (miss : ¬ GhPresented Z w R θ A) :
    GhAboveUnionTests Z w R θ I x f g :=
  (gh_exit_model_alternative Z gap).resolve_right fun coinc =>
    miss ((gh_coincidence_iff_principal_and_failure Z gap point).mp coinc).1

include gap point in
theorem gh_coincidence_threshold (coinc : GhExitModelCoincidence Z w R θ x f g)
    {T : M.Domain} (br : M.MemberSubset B R) (t : Seed (M:=M) B R T) :
    (∃ y : (relativeModel Z T).Domain, y.val=x ∧ Od_d (M:=relativeModel Z T) y) ↔
      ∃ C, M.MemberSubset C R ∧ La_d T C ∧ ¬ GhPresented Z w R θ C := by
  have ap := ((gh_coincidence_iff_principal_and_failure Z gap point).mp coinc).1
  obtain ⟨_,signed,_,od⟩ := point.2.2.2 B T br t
  exact (signed.trans od).symm.trans (gh_principal_exact_threshold Z gap point ap br t)

#print axioms gh_coincidence_iff_principal_and_failure
#print axioms gh_above_tests_of_unpresented_principal
#print axioms gh_coincidence_threshold
end UltimateL.Intro.RankMarker
