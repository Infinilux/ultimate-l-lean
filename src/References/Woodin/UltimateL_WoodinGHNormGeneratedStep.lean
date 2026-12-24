import UltimateL_WoodinGHLocalNameFinite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite

/-! A positive, bounded certificate for membership in rud(A ∪ {A}).
Unlike relative minimality, its soundness does not require the entire
true next layer to be an *element* of the test carrier. Every program
uses only finite lists in the test carrier and its own omega. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 800000

private set_predicate NatBelow / natBelow_m (w F j i) in M :=
  ⟪∃ a ∈ w, ∃ b ∈ w, rd_entry0_sat_l(j,a,F) ∧ rd_entry0_sat_l(i,b,F) ∧ a ∈ b⟫
private theorem below_delta {d} (w F j i : Term d) : (natBelow_m w F j i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))

private set_predicate Row / row_m (w D C n X F i z) in M using K :=
  ⟪z ∈ D ∨ ∃ k ∈ n, ∃ l ∈ n, ∃ j ∈ n, NatBelow(w,F,k,i) ∧ NatBelow(w,F,l,i) ∧ NatBelow(w,F,j,i) ∧
      ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, rd_entry0_sat_l(k,a,X) ∧ rd_entry0_sat_l(l,b,X) ∧ rd_entry0_sat_l(j,c,X) ∧
        (⋁ˡ s ∈ rd_menu_l, rd_graph_sat_l[s] (a,b,c,z))⟫
private theorem row_delta {d} (w D C n X F i z : Term d) : (row_m w D C n X F i z).IsDelta0 :=
  .disj (.mem ..) <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (below_delta ..) <|
    .conj (below_delta ..) <| .conj (below_delta ..) <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    rd_any_delta_l _ _ (fun _=>rd_graph_delta_l ..)

set_predicate GhNormGenerated / ghNormGenerated_m (w V A z) in M :=
  ⟪∃ D ∈ V, KP.succ0_sat_l(D,A) ∧ ∃ n ∈ w, ∃ X ∈ V, ∃ F ∈ V,
    Fn0_d(n,V,X) ∧ Fn0_d(n,w,F) ∧ (∃ j ∈ n, rd_entry0_sat_l(j,z,X)) ∧
      ∀ i ∈ n, ∀ y ∈ V, rd_entry0_sat_l(i,y,X) → Row(w,D,V,n,X,F,i,y)⟫

theorem gh_norm_generated_delta {d} (w V A z : Term d) : (ghNormGenerated_m w V A z).IsDelta0 :=
  .existsMem _ <| .conj (KP.succ0_delta_l ..) <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (fn0_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj (.existsMem _ (rd_entry0_delta_l ..)) <|
    .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (row_delta ..)

include Z in
private theorem run_sound {w V D B n X F : M.Domain} (db : M.MemberSubset D B) (rb : Rd_closed_d B)
    (fx : Fn0_d n V X) (ff : Fn0_d n w F)
    (rows : ∀ i, M.mem i n → ∀ y, M.mem y V → Rd_entry_d i y X → Row (M:=M) w D V n X F i y) :
    ∀ i y, Rd_entry_d i y X → M.mem y B := by
  obtainₛ Q,bad := ⟪m ∈ w | ∃ i ∈ n, ∃ y ∈ V, rd_entry0_sat_l(i,m,F) ∧ rd_entry0_sat_l(i,y,X) ∧ ¬ y ∈ B⟫
  have empty m : ¬M.mem m Q := by
    intro mq
    obtain ⟨h,hq,least⟩ := KP.mem_minimal_exists_d K ⟨m,mq⟩
    obtain ⟨_,i,in',y,yv,ih,iy,ny⟩ := (bad h).mp hq
    apply ny
    rcases rows i in' y yv iy with yd|⟨k,_,l,_,j,_,lk,ll,lj,a,_,b,_,c,_,ka,lb,jc,s,_,op⟩
    · exact db y yd
    · have prev {k a : M.Domain} (low : NatBelow (M:=M) w F k i) (ka : Rd_entry_d k a X) : M.mem a B := by
        obtain ⟨u,uw,v,_,ku,iv,uv⟩ := low
        have eq := (fn0_function_l K ff).1.2 i v h iv ih
        apply Classical.byContradiction
        intro no
        exact least u ((bad u).mpr ⟨uw,k,(fx.bound_l ka).1,a,(fx.bound_l ka).2,ku,ka,no⟩) (eq ▸ uv)
      exact rb s a b c (prev lk ka) (prev ll lb) (prev lj jc) y op
  intro i y iy
  obtain ⟨m,mw,im⟩ := ff.2.1 i (fx.bound_l iy).1
  exact Classical.byContradiction fun no=>empty m ((bad m).mpr ⟨mw,i,(fx.bound_l iy).1,y,(fx.bound_l iy).2,im,iy,no⟩)

include Z in
theorem gh_norm_generated_sound {w V A z B : M.Domain} (step : Jh_step_d A B)
    (proof : GhNormGenerated (M:=M) w V A z) : M.mem z B := by
  obtain ⟨D,_,adj,n,_,X,_,F,_,fx,ff,⟨j,_,jz⟩,rows⟩ := proof
  obtain ⟨D',ad,cl⟩ := step
  have eq := Structure.SuccessorOf.eq Z.1 adj ad
  have spec := rd_closure_spec_l K₁ cl
  exact run_sound Z (eq.symm ▸ spec.2.1) spec.1 fx ff rows j z jz

include Z in
theorem gh_norm_generated_exact {w V A z B : M.Domain} (hw : M.IsOmega w) (tr : M.TransitiveSet V)
    (rud : Rd_closed_d V) (wv : M.MemberSubset w V) (av : M.mem A V) (step : Jh_step_d A B) :
    GhNormGenerated (M:=M) w V A z ↔ M.mem z B := by
  refine ⟨gh_norm_generated_sound Z step,?_⟩
  intro zb
  obtain ⟨D,ad,closure⟩ := step
  have dv := rd_succ_closed_l K rud av ad
  have bv := (rd_closure_spec_l K₁ closure).2.2 V rud (tr D dv)
  obtain ⟨n,X,F,j,nw,fx,ff,jz,rows⟩ := gh_ln_ranked_finite_program Z hw closure zb
  have fv := (fn0_function_l K fx).mono_target_l J bv
  have xv := rd_finite_seq_mem_l Z hw rud av nw fv
  have fi := rd_finite_seq_mem_l Z hw rud av nw ((fn0_function_l K ff).mono_target_l J wv)
  refine ⟨D,dv,ad,n,nw,X,xv,F,fi,fn0_of_function_l K fv,ff,⟨j,(fx.bound_l jz).1,jz⟩,?_⟩
  intro i _ y _ iy
  rcases rows i y iy with yd|⟨k,kn,l,ln,j,jn,lk,ll,lj,a,ab,b,bb,c,cb,ka,lb,jc,op⟩
  · exact .inl yd
  · have lower {j} (h : GhLNRankLT (M:=M) F j i) : NatBelow (M:=M) w F j i := by
      obtain ⟨a,b,ja,ib,lt⟩ := h
      exact ⟨a,(ff.bound_l ja).2,b,(ff.bound_l ib).2,ja,ib,lt⟩
    exact .inr ⟨k,kn,l,ln,j,jn,lower lk,lower ll,lower lj,a,bv a ab,b,bv b bb,c,bv c cb,ka,lb,jc,op⟩

#print axioms gh_norm_generated_sound
#print axioms gh_norm_generated_exact
end UltimateL.Intro.RankMarker
