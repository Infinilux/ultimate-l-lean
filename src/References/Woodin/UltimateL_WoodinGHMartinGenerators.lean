import UltimateL_WoodinGHNoRealList
import UltimateL_WoodinGHVoteLocal

/-! The project's actual Martin measure is supported on singly generated
hulls, but generators do not concentrate. Thus "the witness belongs to
the countable support" does not by itself give a uniform witness, even
for a single first-order relation. This is a check on a proposed method,
not a counterexample to Remark 4.4. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R N P o D U : M.Domain}

/-- Almost every support has at least one generator in that support. -/
theorem gh_martin_generators_large (real : Baire_d J w R) (pow : M.IsPowerSetOf D R)
    (law : GhMartin Z w R N P o D U) :
    ∃ A, M.mem A U ∧ ∀ S, M.mem S A →
      ∃ y, M.mem y R ∧ M.mem y S ∧ GhGenerates Z w R N P o y S := by
  obtainₛ A,read := ⟪S ∈ D | ∃ y, GhGenerates(w,R,N,P,o,y,S)⟫
  obtain ⟨c,_,_,_,h⟩ := gh_tags Z real
  refine ⟨A,(law A).mpr ⟨fun S sa => ((read S).mp sa).1,c,h.ar,?_⟩,?_⟩
  · intro y S gen _
    exact (read S).mpr ⟨(pow S).mpr gen.2.1.1,y,gen⟩
  intro S sa
  obtain ⟨_,y,gen⟩ := (read S).mp sa
  exact ⟨y,gen.2.1.1 y gen.1,gen.1,gen⟩

/-- For any one real, an explicit fine cone of supports that it cannot
generate: take any real missing from its own countable hull. -/
theorem gh_martin_avoids_generator (real : Baire_d J w R) (np : Npair_d J w N)
    (zero : ∀ i, ¬ M.mem i o) (ow : M.mem o w) (pow : M.IsPowerSetOf D R)
    (law : GhMartin Z w R N P o D U) {y} (yr : M.mem y R) :
    ∃ A, M.mem A U ∧ ∀ S, M.mem S A → ¬ GhGenerates Z w R N P o y S := by
  obtain ⟨H,gen⟩ := gh_hull_exists Z (ω := w) N P o yr
  obtain ⟨e,fn,onto⟩ := gh_hull_enumeration Z real np zero ow gen
  obtain ⟨x,xr,outside⟩ := gh_avoid_sample Z real gen.2.1.1 fn onto
  obtain ⟨A,au,inside⟩ := gh_martin_fine Z pow law xr
  refine ⟨A,au,?_⟩
  intro S sa gen'
  exact outside ((gh_hull_eq Z gen' gen) ▸ inside S sa)

/-- No model-internal function chooses one generator per support, not
even on an unspecified measure-one subdomain. No ambient-choice
operation is passed through the ultrafilter. -/
theorem gh_martin_no_generator_selector (real : Baire_d J w R) (dc : Dc_d J w)
    (np : Npair_d J w N) (zero : ∀ i, ¬ M.mem i o) (ow : M.mem o w)
    (pow : M.IsPowerSetOf D R) (law : GhMartin Z w R N P o D U)
    (u : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U) :
    ¬ ∃ B F, M.mem B U ∧ M.IsSetFunction J F ∧ ∀ S, M.mem S B →
      ∃ y, Rd_entry_d S y F ∧ M.mem y R ∧ GhGenerates Z w R N P o y S := by
  rintro ⟨B,F,bu,fn,pick⟩
  obtain ⟨i,inj,_⟩ := ZF.exists_identityBijection Z J w
  have pool : GhCountedPool (M := M) w w := ⟨i,fn0_of_function_l K inj.1,inj.2⟩
  obtain ⟨C,y,cu,cb,same⟩ := gh_stable_sequence Z real.1 dc u cc bu pool (F := F)
    (fun S sb => by
      obtain ⟨z,sz,zr,_⟩ := pick S sb
      exact ⟨z,sz,fn0_of_function_l K ((real.2 z).mp zr)⟩) fn.2
  obtain ⟨S,sc⟩ := u.2.1 C cu
  obtain ⟨z,sz,zr,_⟩ := pick S (cb S sc)
  obtain rfl := fn.2 S y z (same S sc) sz
  obtain ⟨A,au,avoid⟩ := gh_martin_avoids_generator Z real np zero ow pow law zr
  obtain ⟨V,vu,vc,va⟩ := u.1.2.2.2 C A cu au
  obtain ⟨T,tv⟩ := u.2.1 V vu
  obtain ⟨q,tq,_,hq⟩ := pick T (cb T (vc T tv))
  exact avoid T (va T tv) ((fn.2 T _ _ tq (same T (vc T tv))) ▸ hq)

#print axioms gh_martin_generators_large
#print axioms gh_martin_avoids_generator
#print axioms gh_martin_no_generator_selector
end UltimateL.Intro.RankMarker
