import UltimateL_WoodinCodedGateSelection
import UltimateL_WoodinOrdinaryMeasureCodes
import UltimateL_WoodinMeasuredStageCapture

/-! The coordinate diagram commutes with zipping, and both the
soundness and largeness of the actual selected generators follow. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.LevySolovay
universe u
variable {M : Structure.{u}}

theorem zip_coded {Z : M.Models ZF} {w n H Ω Y Q c b s p q a d : M.Domain}
    (code : CoordInj Z w H Ω Y Q c b)
    (fa : Fn0_d n Y a) (fd : Fn0_d n Q d)
    (zip : Td_zip_d s p a) (zip' : Td_zip_d s q d)
    (rec : Fseq_recode_d (kp_pair_l (ZF.modelsKP Z)) c p q) :
    Fseq_recode_d (kp_pair_l (ZF.modelsKP Z)) b a d := by
  let I := kp_pair_l (ZF.modelsKP Z)
  refine ⟨(fn0_function_l (ZF.modelsKP Z) fd).1.1,fun i v => ⟨fun iv => ?_,?_⟩⟩
  · obtain ⟨x,y,ix,iy,tag⟩ := (zip' i v).mp iv
    obtain ⟨z,iz,zy⟩ := (rec.2 i y).mp iy
    obtain ⟨u,tag'⟩ := I.total x z
    have iu := (zip i u).mpr ⟨x,z,ix,iz,tag'⟩
    exact ⟨u,iu,(code.graph u v).mpr ⟨(fa.bound_l iu).2,(fd.bound_l iv).2,x,z,y,tag',tag,zy⟩⟩
  · rintro ⟨u,iu,uv⟩
    obtain ⟨x,z,ix,iz,tag⟩ := (zip i u).mp iu
    obtain ⟨_,_,x',z',y,tag',tag'',zy⟩ := (code.graph u v).mp uv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact (zip' i v).mpr ⟨x,y,ix,(rec.2 i y).mpr ⟨z,iz,zy⟩,tag''⟩

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U z : M.Domain} {G : M.Domain → Prop} (O : Cond_order_d M P U z)
  (g : Generic_d M P U z G)
local_alias "E" => extension_l M Z P U z G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "CE" => preserves_zfc_l O C g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E)

theorem gate_from_old_basis {w Ω κ D B : M.Domain} {H V Y Q F T T' c b n s ν X A : E.Domain}
    (fs₀ : Fseq_space_d I w Ω D) (bound : M.IsPowerSetOf B D)
    (code : CoordInj ZE (e.map w) H (e.map Ω) Y Q c b)
    (lowWords : Fseq_space_d J (e.map w) Q F)
    (nodes : ∀ a, E.mem a T' ↔ E.mem a F ∧ ∃ p, E.mem p T ∧ Fseq_recode_d J b p a)
    (lifts : OldWordBasis C O g e (w := w) V c Ω κ) (hν : E.mem ν V)
    (gate : MeasureGate (M := E) (e.map w) H Y T s ν n X A) :
    ∃ h, E.mem h (e.map B) ∧ Clean (M := E) (e.map w) (e.map Ω) Q T' s h ∧ LargeImage CE c ν h := by
  obtain ⟨k,X₀,U₀,kw,x₀,ul,_,pull,small⟩ := lifts ν hν
  obtain ⟨h,hU,hit⟩ := small A gate.2.2.2.2
  have boundH : M.mem h B := (bound h).mpr fun q hq => (fs₀ q).mpr
    ⟨k,kw,(x₀ q).mp (ul.1.1 h hU q hq)⟩
  refine ⟨e.map h,e.mem.mpr boundH,?_,pull h hU⟩
  intro j jw fs q qh _ d fd zip
  have eq := (fn0_function_l (ZF.modelsKP ZE) fs).2.1.eq ZE.1
    (fn0_function_l (ZF.modelsKP ZE) gate.2.1).2.1
  subst j
  obtain ⟨p,pA,rec⟩ := hit q qh
  obtain ⟨_,a,aT,fa,za⟩ := (gate.2.2.2.1 p).mp pA
  exact (nodes d).mpr ⟨(lowWords d).mpr ⟨n,jw,fn0_function_l (ZF.modelsKP ZE) fd⟩,
    a,aT,zip_coded code fa fd za zip rec⟩

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
