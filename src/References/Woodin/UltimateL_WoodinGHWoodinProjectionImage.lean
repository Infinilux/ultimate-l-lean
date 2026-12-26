import UltimateL_WoodinGHWoodinWideAbsolute
import UltimateL_WoodinGHLarsonFibreAtomic
import UltimateL_WoodinGHMarkedGraph

/-! The (5.4) local test is about truth in a real forcing extension.
The existing accepted-name valuation theorem realizes that extension
inside the ambient ZF model, including for non-externally-well-founded
models. The actual Boolean-code reading, rather than a guessed set of
reals, is absolute along that full map. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal
open UltimateL.Sealing UltimateL.Intro.Remark44.Bounded
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The literal paired-real projection test, read from an actual Boolean code. -/
def GhWideProjection (w R S c f g x : M.Domain) : Prop :=
  ∃ y z, M.mem y R ∧ M.mem z R ∧ GhCodePair w f g x y z ∧ GhWideCodeRead Z w S c z

/-- Lift the actual pair of witnesses and exact code truth through a full
map. The target reals need not all belong to the source. -/
theorem gh_woodin_projection_image (e : FullMap N M) {v S c f g x : N.Domain}
    {R : M.Domain} (hw : N.IsOmega v) (real : Baire_d J (e.map v) R)
    (test : ∃ y z, Fn0_d v v y ∧ GhCodePair v f g x y z ∧ GhWideCodeRead W v S c z) :
    GhWideProjection Z (e.map v) R (e.map S) (e.map c) (e.map f) (e.map g) (e.map x) := by
  obtain ⟨y,z,yf,pair,read⟩ := test
  have py := (rq_fn_image_l W Z e.map e.inj e.full v v y).mp yf
  have pz := gh_code_pair_image W Z e pair
  have code : GhWideCode W v S c := by
    obtain ⟨κ,A,ord,fs,T,R',L,B,p,t,_⟩ := read
    exact ⟨κ,A,ord,fs,T,R',L,B,p,t⟩
  exact ⟨e.map y,e.map z,(real.2 _).mpr (fn0_function_l K py),
    (real.2 _).mpr (fn0_function_l K pz.1),pz,
    (gh_wide_read_absolute Z W e hw real.1 code).mp read⟩

/-- Truth of the original paired-code test in the actual quotient extension,
with all six old parameters read by their checked names. -/
def GhWoodinExtensionProjection (P O b w S c f g x : N.Domain)
    (hit : N.Domain → Prop) (ord : Cond_order_d N P O b)
    (gen : Generic_d N P O b hit) : Prop :=
  let E := extension_l N W P O b hit
  let V := preserves_zf_l ord W gen
  ∃ (v s d a b' t : E.Domain), Gval_d N P O b hit w v ∧
    Gval_d N P O b hit S s ∧ Gval_d N P O b hit c d ∧
    Gval_d N P O b hit f a ∧ Gval_d N P O b hit g b' ∧
    Gval_d N P O b hit x t ∧ E.IsOmega v ∧
    ∃ y z, Fn0_d v v y ∧ GhCodePair v a b' t y z ∧ GhWideCodeRead V v s d z

/-- In (5.4) a true witness of the original code in the actual local
generic extension is genuinely a witness in the original ambient model.
The embedding fixes the checked code, the input real, and the pairing
parameters. No external realization of the forcing extension is assumed. -/
theorem gh_woodin_projection_of_actual_generic (e : FullMap N M)
    {P O b w S c f g x : N.Domain} {R H : M.Domain}
    (ord : Cond_order_d N P O b) (small : M.MemberSubset H (e.map P))
    (gen : Generic_d N P O b (fun p => M.mem (e.map p) H))
    (real : Baire_d J (e.map w) R)
    (test : GhWoodinExtensionProjection W P O b w S c f g x
      (fun p => M.mem (e.map p) H) ord gen) :
    GhWideProjection Z (e.map w) R (e.map S) (e.map c) (e.map f) (e.map g) (e.map x) := by
  let hit := fun p : N.Domain => M.mem (e.map p) H
  let E := extension_l N W P O b hit
  let V := preserves_zf_l ord W gen
  obtain ⟨j,F,_,fixed,_⟩ := gh_larson_fibre_extension_grounded Z W e ord small gen
  obtain ⟨v,s,d,a,b',t,gv,gs,gd,ga,gb,gt,hw,payoff⟩ := test
  have real' : Baire_d J (j.map v) R := (fixed w v gv).symm ▸ real
  have lifted := gh_woodin_projection_image Z V j hw real' payoff
  simpa only [fixed w v gv, fixed S s gs, fixed c d gd,
    fixed f a ga, fixed g b' gb, fixed x t gt] using lifted

#print axioms gh_woodin_projection_image
#print axioms gh_woodin_projection_of_actual_generic
end UltimateL.Intro.RankMarker
