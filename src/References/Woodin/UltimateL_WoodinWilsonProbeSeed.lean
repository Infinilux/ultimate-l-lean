import UltimateL_WoodinNamedNativePair
import UltimateL_WoodinHomStarUnion

/-! The lower names and actual arbitrary full-probe names are carried by
one original-ground supercompact seed, with its native bounded quotient
already validating the lower Wilson certificate. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows UltimateL.CaptureModel UltimateL.Prelim UltimateL.CoveringInternal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ P U : M.Domain} {G : M.Domain → Prop}
local_alias "E" => extension_l M Z P U P G
variable (e : FullMap M E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

/-- A rank certificate carries the actual forcing names and model.
The rank model has its own small forcings and its own real trace. -/
def NativeWilsonAt (s : Stage) (fields : Fin 5 → s.model.Domain) (X : s.model.Domain)
    (V : M.Domain) : Prop :=
  ∃ (nt : Nonempty {x // M.mem x V}) (C₀ : (rt_model_l V nt).Models ZFC)
    (pV : M.mem s.P₀ V) (uV : M.mem s.R₀ V) (wV : M.mem w V) (dV : M.mem δ V),
    let D := rt_model_l V nt
    let W := ZFC.models_zf_l C₀
    let p : D.Domain := ⟨s.P₀,pV⟩
    let u : D.Domain := ⟨s.R₀,uV⟩
    let H := fun q : D.Domain => M.mem q.val s.P₀ ∧ G q.val
    let N := extension_l D W p u p H
    ∃ O : Cond_order_d D p u p, ∃ h : Generic_d D p u p H, ∃ (l : FullMap D N) (i : FullMap N s.model),
      (∀ a, Gval_d D p u p H a (l.map a)) ∧ (∀ a, i.map (l.map a) = s.j.map a.val) ∧
      ∃ (τ : Fin 5 → D.Domain) (b : Fin 5 → N.Domain), (∀ n,
        Qval_d D p u p H (τ n) (b n) ∧
        Qval_d M s.P₀ s.R₀ s.P₀ (fun q => M.mem q s.P₀ ∧ G q) (τ n).val (fields n) ∧
        i.map (b n) = fields n) ∧
      ∃ R₀ X₀, GroundPair (preserves_zf_l O W h) (l.map ⟨w,wV⟩) R₀ X₀ (b 0) (b 1) (b 2) (b 3) (b 4) ∧
        (∀ x, Fn0_d (l.map ⟨w,wV⟩) (l.map ⟨w,wV⟩) x → (N.mem x X₀ ↔ s.model.mem (i.map x) X)) ∧
        WilsonCoverBelow (kp_pair_l (ZF.modelsKP (preserves_zf_l O W h))) (l.map ⟨δ,dV⟩)
          (l.map ⟨w,wV⟩) (b 1) (b 2) (b 3) (b 4)

variable {K : M.Domain} (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (eg : ∀ a, Gval_d M P U P G a (e.map a))

include hi g eg in
/-- A single fine seed simultaneously covers the actual upper probe
names and native copies of the exact lower names. Its cut bounds the
prescribed budget below the moved supercompact. This is not a claim
that the subsequent tail/probe generic diagrams are aligned. -/
theorem fine_probe_seed_with_native_pair
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (high : UnboundedInaccessibles C) (sc : UltimateL.Intro.SupercompactAt I δ)
    (hw : M.IsOmega w) {μ : M.Domain} (oμ : M.IsOrdinal μ)
    {n : Nat} (v : Fin n → E.Domain) (B₀ : M.Domain) (s : Stage)
    {H Y F T S R X : s.model.Domain}
    (card : s.model.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map δ))
    (pair : GroundPair (ZFC.models_zf_l s.zfc) (s.j.map w) R X H Y F T S)
    (cov : WilsonCoverBelow (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map δ)
      (s.j.map w) Y F T S) :
    ∃ θ V, M.IsRegularCardinal I θ ∧ M.IsStrongLimitCardinal I θ ∧ V_d I θ V ∧
      M.mem μ V ∧ M.mem B₀ V ∧ NativeWilsonAt C e s (fun n => [H,Y,F,T,S].get n) X V ∧
      (∃ τ : Fin n → M.Domain, ∀ k, M.mem (τ k) V ∧ Qval_d M P U P G (τ k) (v k)) ∧
      ∃ B L, ∃ m : FineNormal I δ V B L,
        let D := nu_structure_l I m.ultra.1 Z
        let CD := nu_models_zfc_l C m.ultra
        ∃ (j : M.Domain → D.Domain) (z : D.Domain), ∃ _h : UltimateL.CaptureModel.Seed C CD δ V j z,
          (∀ x, Nu_image_d I m.ultra.1 x (j x)) ∧
          ∀ {W π σ c}, CutCopy M D V j z W π σ c → D.mem (c μ) (j δ) := by
  let fields : Fin 5 → s.model.Domain := fun n => [H,Y,F,T,S].get n
  obtain ⟨τ,val⟩ := Classical.axiomOfChoice (fun n => by
    obtain ⟨a,_,read⟩ := value_name_l (fields n)
    exact ⟨a,read⟩)
  let data : Fin 9 → M.Domain := Fin.cases B₀ (Fin.cases δ (Fin.cases s.P₀ (Fin.cases s.R₀ τ)))
  obtain ⟨A,_,elts⟩ := ZF.finite_params_l I Z hw data
  obtain ⟨θ,V,t,reg,sl,rank,μv,_,_,_,_,wv,inc,top,_,B,L,m,j,z,seed,images,large⟩ :=
    single_fine_seed_for_probe_names C (Levy.poset Z hi) g high sc hw oμ (A:=A) v e eg
  have hit k := inc (data k) ((elts _).mpr ⟨k,rfl⟩)
  have packet : M.mem B₀ V := hit 0
  have dV : M.mem δ V := hit 1
  have pv : M.mem s.P₀ V := hit 2
  have uv : M.mem s.R₀ V := hit 3
  have tv n : M.mem (τ n) V := hit n.succ.succ.succ.succ
  have wθ := ZF.v_ordinal_height_l Z rank (hw.isOrdinal (ZF.modelsKP Z)) wv
  let nt : Nonempty {x // M.mem x V} := ⟨⟨w,wv⟩⟩
  let D := rt_model_l V nt
  let iD : FullMap D M := ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,fun a y =>
    ⟨fun h => ⟨⟨y,v_transitive_l I rank _ a.property _ h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨_,_,mdl,good⟩ := zc_inaccessible_l C hw wθ reg sl rank
  let C₀ := good.membership_l I Z hw mdl nt
  let W := ZFC.models_zf_l C₀
  let p : D.Domain := ⟨s.P₀,pv⟩
  let u : D.Domain := ⟨s.R₀,uv⟩
  have O : Cond_order_d D p u p :=
    image_cond_order_reflect_l (ZF.modelsKP W) Z.1 iD.map iD.inj iD.full (Levy.poset Z s.low)
  have names n : M.mem (τ n) V ∧ Qval_d M s.P₀ s.R₀ s.P₀ (fun q => M.mem q s.P₀ ∧ G q) (τ n)
      ([H,Y,F,T,S].get n) := ⟨tv n,val n⟩
  obtain ⟨h,l,i,lg,comm,f,hf,R₀,X₀,gp,tr,lb⟩ :=
    native_rank_named_wilson_pair C rank nt C₀ O s.gen s.j s.ground (Levy.poset Z s.low)
      count hw wθ dV reg sl card pair cov τ names
  refine ⟨θ,V,reg,sl,rank,μv,packet,⟨nt,C₀,pv,uv,wv,dV,O,h,l,i,lg,comm,fun k => ⟨τ k,tv k⟩,f,
    fun k => ⟨(hf k).1,val k,(hf k).2⟩,R₀,X₀,gp,tr,lb⟩,⟨t,top⟩,B,L,m,j,z,seed,images,?_⟩
  exact fun cut => (large cut).1

#print axioms fine_probe_seed_with_native_pair
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
