import UltimateL_WoodinGHScottFixed
import UltimateL_WoodinRemark44JensenCover

/-! The seed is fixed, hence every relative Jensen level is
in the range of the collapse, along with all its members. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {κ U : M.Domain} (choice : GhAlmostChoice Z κ U)
    (ultra : Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l J (And.left ultra) Z

open UltimateL.Sealing
variable (e : FullMap (N) M) (val : ∀ s : Nu_rep_m J κ,
    GhNuValue (M := M) κ U s.graph (e.map (nu_class_l J ultra.1 s)))

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded
variable {ω R A S : M.Domain}

include ultra in
theorem gh_chart_fiber (rows : GhConstantRows (M := M) R κ U)
    {F : M.Domain} (ff : M.IsSetFunctionFromTo J F R S) (onto : M.IsSetSurjectiveOnto J F R S)
    {x} (sub : M.MemberSubset x S) : GhFiber Z κ U x := by
  intro g D du hit
  let G := g.graph
  obtainₛ T,t := ⟪κ ∪ R⟫
  obtainₛ P,_pr,read := ⟪i,r ∈ T |
    ∃ b, rd_entry0_sat_l(i,b,G) ∧ rd_entry0_sat_l(r,b,F)⟫ using J
  obtain ⟨i,_,E,eu,h⟩ := rows P
  obtain ⟨L,lu,ld,le⟩ := ultra.1.2.2.2 D E du eu
  obtain ⟨j,jl⟩ := ultra.2.1 L lu
  obtain ⟨b,bx,jb⟩ := hit j (ld j jl)
  obtain ⟨r,rr,rb⟩ := onto b (sub b bx)
  have ir := (h j (le j jl) r rr).mpr ((read j r).mpr
    ⟨(t j).mpr (.inl (ultra.1.1 L lu j jl)),(t r).mpr (.inr rr),b,jb,rb⟩)
  refine ⟨b,bx,E,eu,fun k ke => ?_⟩
  obtain ⟨_,_,a,ka,ra⟩ := (read k r).mp ((h k ke r rr).mp ir)
  exact ff.1.2 r a b ra rb ▸ ka

include choice val in
theorem gh_nu_seed (rows : GhConstantRows (M := M) R κ U)
    (real : Baire_d J ω R) (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    {p : (N).Domain} (ip : Nu_image_d J ultra.1 S p) : e.map p = S := by
  obtain ⟨F,ff,onto⟩ := seed_surjected_by_reals Z real sub seed
  obtainₛ Y,y := ⟪{S}⟫
  obtainₛ T,t := ⟪S ∪ Y⟫
  have lo x (xt : M.mem x T) : M.MemberSubset x S := by
    rcases (t x).mp xt with xs | xy
    · exact seed.transitive x xs
    · obtain rfl := (y x).mp xy
      exact fun _ h => h
  have tr : M.TransitiveSet T := fun x xt z zx => (t z).mpr (.inl (lo x xt z zx))
  exact gh_nu_fixed Z choice ultra e val tr
    (fun x xt => gh_chart_fiber Z ultra rows ff onto (lo x xt))
    ((t S).mpr (.inr ((y S).mpr rfl))) ip

include choice val in
theorem gh_nu_onto (rows : GhConstantRows (M := M) R κ U)
    (real : Baire_d J ω R) (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d (M := M) S x) : Function.Surjective e.map := by
  obtain ⟨s,im⟩ := nu_image_total_l J ultra.1 Z S
  have eq := gh_nu_seed Z choice ultra e val rows real sub seed im
  intro x
  obtain ⟨a,X,h,hx⟩ := all x
  obtain ⟨q,qa⟩ := gh_nu_covers_ord Z choice ultra e val h.1
  obtain ⟨Y,hy⟩ := ja_value_exists_l s (ZF.models_kpi_l (gh_nu_zf Z choice ultra)) q
  have up := ja_value_image_l e.map e.inj e.full hy
  have lev : Relative.Ja_value_d (M := M) S a (e.map Y) := eq ▸ qa ▸ up
  have yx := ja_value_unique_l S (ZF.models_kpi_l Z) lev h.2
  obtain ⟨p,_,px⟩ := (e.full Y x).mp (yx.symm ▸ hx)
  exact ⟨p,px⟩

#print axioms gh_chart_fiber
#print axioms gh_nu_seed
#print axioms gh_nu_onto
end UltimateL.Intro.RankMarker
