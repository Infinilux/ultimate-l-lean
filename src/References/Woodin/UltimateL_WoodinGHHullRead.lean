import UltimateL_WoodinGHHullCollapse
import UltimateL_WoodinGHWitnessDigitRead

/-! Read ordinary formulas through the collapsed elementary map. In
particular, existential bounded certificates with fixed parameters descend. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)

include hw in
theorem gh_hull_agree (h : GhHullMap Z w X A B j)
    (nb : Nonempty {z // M.mem z B}) (nx : Nonempty {z // M.mem z X})
    {l : Nat} (φ : Formula 1 l) (cl : φ.FreeClosed)
    (η : Env (rt_model_l B nb) l) (ρ : Env (rt_model_l X nx) l)
    (link : ∀ i, Rd_entry_d (η.bound i).val (ρ.bound i).val j) :
    Formula.satisfies η φ ↔ Formula.satisfies ρ φ := by
  obtain ⟨_,_,_,_,d,S,c,R,mb,mx,emb⟩ := h
  rw [smem_formula_l J mb nb φ η,smem_formula_l J mx nx φ ρ]
  exact smap_source_l J Z hw mb.1 mx.1 emb φ cl _ _ link

variable (ψ : Formula 1 3) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

include hw dl in
theorem gh_hull_entry (tx : M.TransitiveSet X) (h : GhHullMap Z w X A B j)
    (ax : M.MemberSubset A X) (pa : M.mem p A) (qa : M.mem q A)
    (hit : ∃ t, M.mem t X ∧ Pat.denote (ja_env_l q) p t) :
    ∃ t, M.mem t B ∧ Pat.denote (ja_env_l q) p t := by
  have ab := h.2.2.1
  have fix := h.2.2.2.1
  let nb : Nonempty {z // M.mem z B} := ⟨⟨q,ab q qa⟩⟩
  let nx : Nonempty {z // M.mem z X} := ⟨⟨q,ax q qa⟩⟩
  let bq : (rt_model_l B nb).Domain := ⟨q,ab q qa⟩
  let xq : (rt_model_l X nx).Domain := ⟨q,ax q qa⟩
  let bp : (rt_model_l B nb).Domain := ⟨p,ab p pa⟩
  let xp : (rt_model_l X nx).Domain := ⟨p,ax p pa⟩
  have law := gh_hull_agree Z hw h nb nx (.existsE ψ) cl
    ((ja_env_l bq).push bp) ((ja_env_l xq).push xp)
    (Fin.cases (fix p pa) (fun _ => fix q qa))
  rw [Formula.satisfies_exists_iff,Formula.satisfies_exists_iff] at law
  obtain ⟨t,xt,ok⟩ := hit
  obtain ⟨u,yes⟩ := law.mpr ⟨⟨t,xt⟩,(BinarySchema.read_open ψ cl _ _ _).mp
    ((gh_entry_absolute ψ cl dl tx nx xq xp ⟨t,xt⟩).mpr ok)⟩
  exact ⟨u.val,u.property,(gh_entry_absolute ψ cl dl h.1 nb bq bp u).mp
    ((BinarySchema.read_open ψ cl _ _ _).mpr yes)⟩

#print axioms gh_hull_agree
#print axioms gh_hull_entry
end UltimateL.Intro.RankMarker
