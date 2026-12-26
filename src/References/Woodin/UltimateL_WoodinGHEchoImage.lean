import UltimateL_WoodinGHEchoRead

/-! Every second answer has the first answer's full theory on the
chosen support and the transported code, for any closed test. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable (φ : Formula 1 2) (cl : φ.FreeClosed) (fixed : Bool)

include hw cl in
set_option maxHeartbeats 1900000 in
theorem gh_echo_image (bh : Kh_counted_d w B) (tb : M.TransitiveSet B) (ab : M.mem a B)
    (step : GhEchoArrow Z fixed w x a B r b C s f) (point : GhMovePoint (M:=M) φ B r x) :
    GhMovePoint (M:=M) φ C s x := by
  obtain ⟨_,_,_,_,_,elem,rs,xx,_,_,keep⟩ := step
  have map : GhHullMap Z w C a B f :=
    ⟨tb,gh_thin_small Z hw bh,tb a ab,keep,elem⟩
  have fn := (gh_echo_elem_inj Z elem).1
  have sc := fn.output_mem_of_pairMember rs
  have xc := fn.output_mem_of_pairMember xx
  obtain ⟨rb,xb,hit⟩ := point
  let nb : Nonempty {z // M.mem z B} := ⟨⟨x,xb⟩⟩
  let nc : Nonempty {z // M.mem z C} := ⟨⟨x,xc⟩⟩
  let η : Env (rt_model_l B nb) 2 := ⟨Fin.cases ⟨x,xb⟩ (fun _ => ⟨r,rb⟩),fun _ => ⟨r,rb⟩⟩
  let ρ : Env (rt_model_l C nc) 2 := ⟨Fin.cases ⟨x,xc⟩ (fun _ => ⟨s,sc⟩),fun _ => ⟨s,sc⟩⟩
  exact ⟨sc,xc,(gh_hull_agree Z hw map nb nc φ cl η ρ (Fin.cases xx (fun _ => rs))).mp hit⟩

include hw in
theorem gh_echo_agree (bh : Kh_counted_d w B) (tb : M.TransitiveSet B) (ab : M.mem a B)
    (step : GhEchoArrow Z fixed w x a B r b C s f)
    (nb : Nonempty {z // M.mem z B}) (nc : Nonempty {z // M.mem z C})
    {m} (ψ : Formula 1 m) (closed : ψ.FreeClosed)
    (η : Env (rt_model_l B nb) m) (ρ : Env (rt_model_l C nc) m)
    (same : ∀ i, M.mem (η.bound i).val a ∧ (η.bound i).val = (ρ.bound i).val) :
    Formula.satisfies η ψ ↔ Formula.satisfies ρ ψ := by
  obtain ⟨_,_,_,_,_,elem,_,_,_,_,keep⟩ := step
  have map : GhHullMap Z w C a B f :=
    ⟨tb,gh_thin_small Z hw bh,tb a ab,keep,elem⟩
  apply gh_hull_agree Z hw map nb nc ψ closed η ρ
  intro i
  rw [← (same i).2]
  exact keep _ (same i).1

#print axioms gh_echo_image
#print axioms gh_echo_agree
end UltimateL.Intro.RankMarker
