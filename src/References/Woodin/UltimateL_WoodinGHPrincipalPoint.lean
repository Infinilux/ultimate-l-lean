import UltimateL_WoodinGHPrincipalSeed
import UltimateL_WoodinGHClosedGenerator

/-! Fixing the standard decoder now yields a least support for the
point, even when the proposed replacement is allowed to change the
formula. The minimum may be a nonpresented real set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhPrincipalPoint (R θ I x A U : M.Domain) : Prop :=
  M.MemberSubset A R ∧ Seed (M:=M) A R U ∧ GhNamedOriginalRoot Z R θ U x decode ∧
      ∀ B S, M.MemberSubset B R → Seed (M:=M) B R S →
      (GhNamedOriginalRoot Z R θ S x decode ↔ GhSignedReducible Z R I A B) ∧
      (GhSignedReducible Z R I A B ↔ La_d S A) ∧
      (La_d S A ↔ ∃ φ : Formula 1 2, φ.FreeClosed ∧ GhNamedOriginalRoot Z R θ S x φ) ∧
      (La_d S A ↔ ∃ y : (relativeModel Z S).Domain, y.val=x ∧ Od_d (M:=relativeModel Z S) y)

set_option maxHeartbeats 1500000 in
theorem gh_principal_point_of_od {w R θ x D V I : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (dr : M.MemberSubset D R) (t : Seed (M:=M) D R V) (all : ∀ y, La_d V y)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (xr : M.mem x R) (od : Od_d x) :
    ∃ A U, GhPrincipalPoint Z R θ I x A U := by
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨_,T,G,_,_,lev,fn,onto,_,_,⟨st,jr⟩,hx,agree⟩ :=
    gh_select_od_limit_test Z real th dr t all xr od (gh_raw_od_m decode) (gh_raw_od_closed decode decode_closed)
  obtain ⟨E,er,yes⟩ := gh_alternative_from_local_root Z real dc idx xr dr t
    (ja_transitive_l V (ZF.models_kpi_l Z) t.transitive lev.2) fn onto st jr decode decode_closed
    ⟨hx,agree.mpr (gh_decode_at_od Z od)⟩
  obtain ⟨A,U,ar,u,root,cone⟩ := gh_principal_seed_for_formula Z real dc th xr idx finite mn er
    decode decode_closed yes
  refine ⟨A,U,ar,u,root,fun B S br s => ?_⟩
  obtain ⟨n,h⟩ := cone B S br s
  have eq : La_d S A ↔ ∃ φ : Formula 1 2, φ.FreeClosed ∧ GhNamedOriginalRoot Z R θ S x φ :=
    ⟨fun a => ⟨decode,decode_closed,n.mpr (h.mpr a)⟩,
      fun ⟨_,cl,r⟩ => h.mp (n.mp (gh_canonical_root_of_any_named_root Z real dc th br s xr finite mn cl r))⟩
  exact ⟨n,h,eq,eq.trans (gh_seed_point_iff_named_root Z real dc th br s xr finite mn).symm⟩

theorem gh_principal_presented_iff_good_seed {w R θ I x A U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (principal : GhPrincipalPoint Z R θ I x A U) :
    GhPresented Z w R θ A ↔
    ∃ B S, GhPresented Z w R θ B ∧ M.MemberSubset B R ∧ Seed (M:=M) B R S ∧
      ∃ φ : Formula 1 2, φ.FreeClosed ∧ GhNamedOriginalRoot Z R θ S x φ := by
  obtain ⟨ar,t,r,law⟩ := principal
  refine ⟨fun h => ⟨A,U,h,ar,t,decode,decode_closed,r⟩,?_⟩
  rintro ⟨B,S,p,br,s,any⟩
  obtain ⟨_,signed,names,_⟩ := law B S br s
  exact gh_presented_down Z real ad dc th finite p (signed.mpr (names.mpr any))

theorem gh_principal_presented_iff_witness_closed {w R θ I x A U f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (principal : GhPrincipalPoint Z R θ I x A U)
    (xr : M.mem x R) (idx : Kc_index_d J w f g)
    (closed : GhPresentedSeedClosed Z w R θ) :
    GhPresented Z w R θ A ↔ GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  constructor
  · intro pres
    obtain ⟨E,_,_,p,ok⟩ := gh_decoder_of_named_root_in_closed_seed Z real dc th closed pres
      principal.2.1 xr idx decode decode_closed principal.2.2.1
    exact ⟨decode,decode_closed,E,ok,p⟩
  rintro ⟨φ,cl,E,yes,p⟩
  have er : M.MemberSubset E R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := p
    exact fun z h => ((law z).mp h).1
  obtain ⟨S,t⟩ := seed_exists Z E R
  exact (gh_principal_presented_iff_good_seed Z real ad dc th finite principal).mpr
    ⟨E,S,p,er,t,φ,cl,gh_actual_named_original_root Z real dc th er t xr idx er (t.contains_left Z) φ cl yes⟩

#print axioms gh_principal_point_of_od
#print axioms gh_principal_presented_iff_good_seed
#print axioms gh_principal_presented_iff_witness_closed
end UltimateL.Intro.RankMarker
