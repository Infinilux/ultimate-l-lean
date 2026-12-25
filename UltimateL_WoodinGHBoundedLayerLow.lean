import UltimateL_WoodinGHBoundedLayerCompare

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


section Raw
variable {N : Structure.{0}} {𝒞 : OrderedPairConvention}
  (J₁ : 𝒞.Interpretation N) (hE : Extensional N)

set_predicate GhLayerRawLow / ghLayerRawLow_m (w q) in N using J₁,hE :=
  ⟪∃ τ α z t p, KP.succ0_sat_l(τ,w) ∧ KP.succ0_sat_l(α,τ) ∧
    oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q)⟫
end Raw

/-- The original formula interpreted in the displayed layer, plus
an independent check of the ordinal rank used by *that* formula. -/
noncomputable def ghLayerLowDecode_m {d} (w L q x : Term d) : Formula 1 d :=
  .conj (ghSlide_m decode L (Fin.cases x (fun _ => q)))
    (ghSlide_m (n:=2) (ghLayerRawLow_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1))
      L (Fin.cases w (fun _ => q)))

theorem gh_layer_low_decode_delta {d} (w L q x : Term d) : (ghLayerLowDecode_m w L q x).IsDelta0 :=
  .conj (gh_slide_delta ..) (gh_slide_delta ..)

theorem gh_layer_low_decode_closed {d} (w L q x : Term d) (cw : w.freeSupport = []) (cl : L.freeSupport = [])
    (cq : q.freeSupport = []) (cx : x.freeSupport = []) : (ghLayerLowDecode_m w L q x).FreeClosed :=
  ⟨gh_slide_closed _ decode_closed _ _ cl (Fin.cases cx (fun _ => cq)),
    gh_slide_closed _ (ghLayerRawLow_m_freeClosed _ _ rfl rfl) _ _ cl
      (Fin.cases cw (fun _ => cq))⟩

def GhLayerLowDecode (L w q x : M.Domain) : Prop := ∃ τ α X D,
  M.SuccessorOf τ w ∧ M.SuccessorOf α τ ∧ GhCutFrame Z L w q x α X D

include Z in
set_option maxHeartbeats 1750000 in
theorem gh_layer_low_decode_read {n} (hw : M.IsOmega w)
    (tr : M.TransitiveSet L) (rd : Rd_closed_d L)
    (wl : M.mem w L) (ql : M.mem q L) (xl : M.mem x L)
    (ρ : Env M n) (ω₀ L₀ q₀ x₀ : Term n) (ew : ω₀.eval ρ = w)
    (el : L₀.eval ρ = L) (eq : q₀.eval ρ = q) (ex : x₀.eval ρ = x) :
    Formula.satisfies ρ (ghLayerLowDecode_m ω₀ L₀ q₀ x₀) ↔ GhLayerLowDecode Z L w q x := by
  let ne : Nonempty {v // M.mem v L} := ⟨⟨x,xl⟩⟩
  let N := rt_model_l L ne
  let I₀ := rt_pair_l tr ne Z.1 (gh_rud_pair Z rd)
  let r : N.Domain := ⟨x,xl⟩
  let m : N.Domain := ⟨w,wl⟩
  let v : N.Domain := ⟨q,ql⟩
  let η : Env N 2 := ⟨Fin.cases r (fun _ => v),fun _ => v⟩
  let σ : Env N 2 := ⟨Fin.cases m (fun _ => v),fun _ => v⟩
  have hit : Formula.satisfies η decode ↔ GhFixedHit (M:=M) L q x :=
    ⟨fun h => ⟨ql,xl,h⟩,fun ⟨_,_,h⟩ => h⟩
  have d := gh_slide_sat tr ne decode decode_closed η ρ L₀ (Fin.cases x₀ (fun _ => q₀))
    el (Fin.cases ex (fun _ => eq))
  have c := (gh_slide_sat tr ne _
    (ghLayerRawLow_m_freeClosed (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) rfl rfl) σ ρ
    L₀ (Fin.cases ω₀ (fun _ => q₀)) el (Fin.cases ew (fun _ => eq))).trans
    (ghLayerRawLow_sat_l I₀ (rt_model_ext_l Z.1 tr ne) σ (.bound 0) (.bound 1))
  rw [ghLayerLowDecode_m,Formula.satisfies_conj_iff,d,c,hit]
  constructor
  · rintro ⟨yes,τ,α,z,t,p,sw,st,atc,tqc⟩
    obtain ⟨b,X,D,frame⟩ := (gh_cut_frames Z tr rd hw wl).mp yes
    have old := frame
    obtain ⟨z',p',t',_,_,_,_,_,_,_,_,_,btc,tqc',_⟩ := old
    have pair := (gh_pair_cert_read Z tr ne rd t p v).mp tqc
    have ipair := (gh_pair_cert_read Z tr ne rd α z t).mp atc
    obtain ⟨te,_⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z tqc') (gh_pair_cert_ambient Z pair)
    subst t'
    obtain ⟨be,_⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z btc) (gh_pair_cert_ambient Z ipair)
    exact ⟨τ.val,α.val,X,D,(rt_successor_l tr ne Z.1 τ m).mp sw,
      (rt_successor_l tr ne Z.1 α τ).mp st,be ▸ frame⟩
  · rintro ⟨τ,α,X,D,sw,st,frame⟩
    refine ⟨(gh_cut_frames Z tr rd hw wl).mpr ⟨α,X,D,frame⟩,?_⟩
    obtain ⟨z,p,t,_,_,_,_,_,_,_,_,_,atc,tqc,_⟩ := frame
    let a : N.Domain := ⟨α,atc.1⟩
    let b : N.Domain := ⟨τ,tr α atc.1 τ st.predecessor_mem⟩
    let z' : N.Domain := ⟨z,atc.2.1⟩
    let t' : N.Domain := ⟨t,tqc.1⟩
    let p' : N.Domain := ⟨p,tqc.2.1⟩
    exact ⟨b,a,z',t',p',(rt_successor_l tr ne Z.1 b m).mpr sw,
      (rt_successor_l tr ne Z.1 a b).mpr st,(gh_pair_cert_read Z tr ne rd a z' t').mpr atc,
      (gh_pair_cert_read Z tr ne rd t' p' v).mpr tqc⟩

#print axioms gh_layer_low_decode_delta
#print axioms gh_layer_low_decode_closed
#print axioms gh_layer_low_decode_read
end UltimateL.Intro.RankMarker
