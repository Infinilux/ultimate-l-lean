import UltimateL_WoodinSTLocalAtlas
import UltimateL_WoodinSTStrongCompile

/-! Canonical strong outputs exist *before* a low-product estimate.
The alphabet is a subordinal of the actual cone product; weak
inequality suffices for the final family join. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w S R D U E A₀ ξ ν Words T H L F r κ z W V Hwide δwide qwide : M.Domain}
variable {T₀ F₀ pc bc oc hc X P Q B τ : M.Domain}

set_option maxHeartbeats 3600000 in
set_predicate GhSTOutput / ghSTOutput_m (w S R E T H L F r κ F₀ pc bc oc hc X P Q B τ) in M using Z, Z.1, J :=
  ⟪∃ D U G AV PL QL BL TL U₀, GhSTPickedAtlas(w,S,R,E,T,H,L,F,r,D,U,G,AV,PL,QL,BL,TL) ∧
    GhSTTraceMeasure(G,U,U₀) ∧ GhSTCompiled(w,G,U₀,κ,F₀,pc,bc,oc,hc,AV,PL,QL,BL,TL,X,P,Q,B,τ)⟫

theorem gh_st_output_unique {X' P' Q' B' τ' : M.Domain}
    (labels : GhLarsonAtomLabels Z w T₀ F₀ pc bc oc hc)
    (h : GhSTOutput Z w S R E T H L F r κ F₀ pc bc oc hc X P Q B τ)
    (k : GhSTOutput Z w S R E T H L F r κ F₀ pc bc oc hc X' P' Q' B' τ') :
    X=X' ∧ P=P' ∧ Q=Q' ∧ B=B' ∧ τ=τ' := by
  obtain ⟨_,_,_,_,_,_,_,_,u,p,t,m⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,u',p',t',m'⟩ := k
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_st_local_unique Z p p'
  have same : u=u' := Z.1.eq_of_same_members _ _ fun C => (t C).trans (t' C).symm
  subst u'
  exact gh_st_compiled_unique Z labels m m'

set_option maxHeartbeats 4000000 in
theorem gh_st_output_exists
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (labels : GhLarsonAtomLabels Z w T₀ F₀ pc bc oc hc)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (base : Seed (M:=M) S S A₀)
    (source : GhLarsonBooleanSource Z w R E ν Words T H L F r)
    (fields : La_d A₀ Words ∧ La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ r)
    (product : GhLarsonOmegaTwoProduct Z w S R D U κ z W V Hwide δwide qwide)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) :
    ∃ X Hs O Runs Pay P Q B τ,
      GhSTOutput Z w S R E T H L F r κ F₀ pc bc oc hc X P Q B τ ∧
      GhLarsonStrongCodeOutput Z w X Hs O Runs Pay P Q B τ E ∧ M.MemberSubset X δwide := by
  obtain ⟨G,_,_,_,_,_,_,_,AV,PL,QL,BL,TL,EL,Vgood,picked,gu,chart⟩ :=
    gh_st_local_exists Z real ad dc degrees mu ultra base oξ sξ source fields ne
  obtain ⟨U',V',H',q',trace,ultra',cc',vr,wideBounds,fam',wide',_⟩ :=
    gh_var_addresses_on_large Z real.1 ultra cc gu product.bounds product.family product.ordinal
  have one d a (row : Rd_entry_d d a Vgood) : Rd_entry_d d a V' := by
    obtain ⟨dg,v⟩ := (chart.wide d a).mp row
    have dd := ((picked.2.2.1 d).mp dg).1
    obtain ⟨x,xr,dx⟩ := (degrees d).mp dd
    obtain ⟨A,seed⟩ := seed_exists Z S x
    exact (vr.2 d a).mpr ⟨dg,(product.values d a).mpr ⟨dd,
      gh_larson_good_omega_two_is_omega_two Z real.1 xr dx seed v⟩⟩
  have data d A (da : Rd_entry_d d A AV) :
      ∃ a, Rd_entry_d d a V' ∧ M.IsOrdinal A ∧ M.MemberSubset A a ∧ (∃ x, M.mem x A) := by
    obtain ⟨a,_,dw⟩ := chart.wf.2.1 d (chart.av.bound_l da).1
    exact ⟨a,one d a dw,chart.narrow Z da dw⟩
  have bounds : GhVarAddressBound (M:=M) G _ AV κ z :=
    ⟨chart.av,wideBounds.zeroBound,fun d A da => by
      obtain ⟨a,da',_,sub,_⟩ := data d A da
      exact fun x xa => wideBounds.bound d a da' x (sub x xa),
      fun d A da => by
        obtain ⟨_,_,ord,_,nz⟩ := data d A da
        exact ord.empty_mem_of_nonempty K nz product.zero⟩
  have countable d (_ : M.mem d G) A (da : Rd_entry_d d A AV) :
      ∃ e, Fn0_d w A e ∧ M.IsSetSurjectiveOnto J e w A := by
    have ord := chart.ords Z da
    obtain ⟨a,da',_,sub,nz⟩ := data d A da
    obtain ⟨oa,ak⟩ := product.small d a ((vr.2 d a).mp da').2
    have Aκ : M.mem A κ := by
      rcases KP.ordinal_trichotomy_l K ord oa with rfl | lt | gt
      · exact ak
      · exact product.hartogs.1.transitive _ ak _ lt
      · exact (KP.mem_irrefl_d K a (sub a gt)).elim
    exact gh_larson_countable_nonempty_onto Z nz ((product.hartogs.2 A ord).mp Aκ)
  have top := (trace G).mpr ⟨gu,fun _ h => h⟩
  obtain ⟨_,X,_,Hs,O,Runs,Pay,P,Q,B,τ,_,_,compiled,code⟩ :=
    gh_st_strong_compile Z labels real.1 dc ultra' cc' product.hartogs.1 bounds
      (fun _ _ da => chart.ords Z da) chart.pf chart.qf chart.bf chart.tf
      top countable (fun _ _ _ _ _ _ _ da dp dq db dt => chart.localRows Z da dp dq db dt)
      (fun x xf xe => chart.points Z mu ultra.1.base_l gu trace bounds.bound
        ((real.2 x).mpr (fn0_function_l K xf)) xe)
  refine ⟨X,Hs,O,Runs,Pay,P,Q,B,τ,⟨D,U,G,AV,PL,QL,BL,TL,U',picked,trace,compiled⟩,code,?_⟩
  obtain ⟨q,_,⟨H,read,ord,fn,onto,law⟩,_⟩ := compiled
  have addr : GhVarOrdinalAddress Z G U' κ H X q := ⟨ord,fn,onto,law⟩
  refine gh_var_address_compare_bound Z ultra'.1.base_l top wideBounds.functions (fun _ h => h)
    ?_ read fam' addr wide'
  intro d _ A a da dw
  obtain ⟨a',dw',_,sub,_⟩ := data d A da
  exact ((fn0_function_l K wideBounds.functions).1.2 d a' a dw' dw) ▸ sub

#print axioms gh_st_output_exists
#print axioms gh_st_output_unique
end UltimateL.Intro.RankMarker
