import UltimateL_SingleGraph
import UltimateL_CollapseRank

/-!
# Naming Vδ and its initial hierarchy

Both unique definitions are evaluated in the ambient rank Vθ. This
provides the whole graph β ↦ Vβ in X, not just the stage values for
β ∈ X. We do not assume that X itself is a model of replacement.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} {a : Parameters M} {X θ A W δ V : M.Domain}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

theorem named_hierarchy (Z : M.Models ZF)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) θ A) (lim : M.IsLimitOrdinal θ)
    (ex : Elem M rd(W) A X) (dx : M.mem δ X)
    (rv : V_d (kp_pair_l (ZF.modelsKP Z)) δ V) :
    M.mem V X ∧ ∃ F, M.mem F X ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F δ V ∧
      ∀ β, M.mem β δ → ∀ R, M.PairMember (kp_pair_l (ZF.modelsKP Z)) β R F ↔
        V_d (kp_pair_l (ZF.modelsKP Z)) β R := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have tr := v_transitive_l I rank
  have da := ex.1 _ dx
  have va := ZF.v_mem_l I Z rv rank (ZF.v_ordinal_height_l Z rank (v_ordinal_l I rv) da)
  let na : Nonempty {x // M.mem x A} := ⟨⟨δ,da⟩⟩
  let φ : Formula 1 2 := v_sigma_m (.bound 1) .newest
  obtain ⟨ψ,read⟩ := read_project.{u} φ (v_sigma_m_freeClosed _ _ rfl rfl)
  have eval (v : Fin 2 → M.Domain) (hv : ∀ i, M.mem (v i) A) :
      Sat M rd(W) A ψ v ↔ V_d I (v 1) (v 0) := by
    let ρ : Env (rt_model_l A na) 2 := ⟨fun i => ⟨v i,hv i⟩,fun _ => ⟨δ,da⟩⟩
    exact (read rd(W) ρ).trans ((vr_sat_l (ZF.modelsKP Z) tr na ρ (.bound 1) .newest).trans
      (relative_rank_iff Z lim rank (hv 1) (hv 0)))
  have vx : M.mem V X := by
    refine mem_of_definable ex ⟨1,ψ,fun _ => δ,fun _ => dx,va,?_,?_⟩
    · exact (eval _ (push_mem va (fun _ => da))).mpr rv
    · intro y ya sat
      exact ZF.v_unique_l I Z ((eval _ (push_mem ya (fun _ => da))).mp sat) rv
  let slots : Fin 2 → Fin 3 := push 1 (fun _ => 0)
  have rel := (((Presented.member (r := rd(W)) (A := A) dx (0 : Fin 3)).conj (Presented.member vx 1)).conj
    (((Presented.ofSat ψ).reindex slots).conj (Presented.ofSat (.ordered 2 0 1)))).ex.ex
  obtainₛ B,prod := ⟪δ × V⟫ using I
  have ba := ZF.v_product_mem_l I Z rank lim da va prod
  obtain ⟨g,dg,code⟩ := definable_restriction Z (W := W) tr ba
    (fun g sub => v_subset_mem_l I rank ba sub) rel (by
      rintro p pa ⟨y,_,t,_,⟨td,yv⟩,_,pair⟩
      exact (prod p).mpr ⟨t,td,y,yv,(sat_ordered tr _ 2 0 1 pa).mp pair⟩)
  have vars (x y p : M.Domain) (xa : M.mem x A) (ya : M.mem y A) :
      ∀ i, M.mem (push x (push y (fun _ : Fin 1 => p)) (slots i)) A :=
    fun i => Fin.cases ya (fun _ => xa) i
  have valid {x y} (xy : M.PairMember I x y g) : M.mem x δ ∧ V_d I x y := by
    obtain ⟨p,xp,pg⟩ := xy
    obtain ⟨pa,b,hb,t,ht,⟨td,_⟩,sat,pair⟩ := (code p).mp pg
    obtain ⟨rfl,rfl⟩ := I.injective xp ((sat_ordered tr _ 2 0 1 pa).mp pair)
    exact ⟨td,(eval _ (vars x y p ht hb)).mp sat⟩
  have edge {x y} (xd : M.mem x δ) (hy : V_d I x y) : M.PairMember I x y g := by
    have yv := ZF.v_mem_l I Z hy rv xd
    have ya := tr _ va _ yv
    have xa := tr _ da _ xd
    obtain ⟨p,pair⟩ := I.total x y
    have pa := tr _ ba _ ((prod p).mpr ⟨x,xd,y,yv,pair⟩)
    exact ⟨p,pair,(code p).mpr ⟨pa,y,ya,x,xa,⟨xd,yv⟩,
      (eval _ (vars x y p xa ya)).mpr hy,(sat_ordered tr _ 2 0 1 pa).mpr pair⟩⟩
  have total x (xd : M.mem x δ) : ∃ y, M.mem y V ∧ M.PairMember I x y g := by
    obtain ⟨y,hy⟩ := ZF.v_exists_l I Z ((v_ordinal_l I rv).mem xd)
    exact ⟨y,ZF.v_mem_l I Z hy rv xd,edge xd hy⟩
  refine ⟨vx,g,mem_of_definable ex dg,⟨⟨?_,?_⟩,?_,total⟩,
    fun _ xd _ => ⟨fun h => (valid h).2,edge xd⟩⟩
  · intro p pg
    obtain ⟨pa,b,_,t,_,_,_,pair⟩ := (code p).mp pg
    exact ⟨t,b,(sat_ordered tr _ 2 0 1 pa).mp pair⟩
  · intro x y w hy hw
    exact ZF.v_unique_l I Z (valid hy).2 (valid hw).2
  · intro x
    exact ⟨fun xd => (total x xd).elim fun y hy => ⟨y,hy.2⟩,
      fun ⟨_,h⟩ => (valid h).1⟩

variable (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem high_named_hierarchy (data : a.Data I) (hx : a.HighCond I X) :
    M.mem a.towerRank X ∧ ∃ F, M.mem F X ∧ M.IsSetFunctionFromTo I F a.delta a.towerRank ∧
      ∀ β, M.mem β a.delta → ∀ R, M.PairMember I β R F ↔ V_d I β R := by
  obtain ⟨W,_,_,p⟩ := (Parameters.Data.posets C data).2
  exact named_hierarchy Z data.highRank p.limit (hx.1.agree p.agrees)
    (hx.2.1 _ (by simp [Parameters.highNames])) data.towerData.rank

end UltimateL.CoveringInternal
