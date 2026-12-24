import UltimateL_WoodinGHNormMicroTape
import UltimateL_WoodinGHReadyDecoderSupport

/-! Actual finite ordinal-code tables have a single finite rud microstep
support at a *successor* Jensen level. Finiteness is the model's own,
not the metatheoretic finiteness of a list of rows. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1000000

def GhMicroAt (M : Structure.{0}) (Q : M.Domain) (p : M.Domain → Prop) : Prop :=
  ∃ i L, Rd_entry_d i L Q ∧ p L

variable {w V U A P Q : M.Domain} (hw : M.IsOmega w) (tower : GhNormMicroTower Z w V U A P Q)

include Z hw tower in
theorem gh_norm_micro_at_join {p q : M.Domain → Prop}
    (a : GhMicroAt M Q p) (b : GhMicroAt M Q q) :
    GhMicroAt M Q (fun T => (∃ X, M.MemberSubset X T ∧ p X) ∧ ∃ Y, M.MemberSubset Y T ∧ q Y) := by
  obtain ⟨i,X,ix,px⟩ := a
  obtain ⟨j,Y,jy,qy⟩ := b
  have f := tower.function
  have inc := ZF.cc_increasing_of_successor_l J Z hw f
    (fun i j X Y s ix jy z zx => (tower.next i j X Y s ix jy z).mpr (.inl zx))
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem (f.input_mem_of_pairMember ix))
      ((hw.isOrdinal K).mem (f.input_mem_of_pairMember jy)) with eq|ij|ji
  · subst j
    obtain rfl : X=Y := f.1.2 i X Y ix jy
    exact ⟨i,X,ix,⟨X,fun _=>id,px⟩,X,fun _=>id,qy⟩
  · exact ⟨j,Y,jy,⟨X,inc i j X Y ij ix jy,px⟩,Y,fun _=>id,qy⟩
  · exact ⟨i,X,ix,⟨X,fun _=>id,px⟩,Y,inc j i Y X ji jy ix,qy⟩

include Z hw tower in
theorem gh_norm_micro_at_finite (l : List M.Domain) (all : ∀ x∈l, M.mem x U) :
    GhMicroAt M Q (fun T=>∀ x∈l, M.mem x T) := by
  induction l with
  | nil =>
    obtain ⟨e,ee,_⟩ := hw.1.1
    exact ⟨e,A,tower.zero e ee,fun x hx=>(List.not_mem_nil hx).elim⟩
  | cons x xs ih =>
    obtain ⟨i,L,il,xl⟩ := (tower.union_eq x).mp (all x (by simp))
    have here : GhMicroAt M Q (M.mem x) := ⟨i,L,il,xl⟩
    obtain ⟨j,T,jt,⟨B,bt,xb⟩,C,ct,xc⟩ := gh_norm_micro_at_join Z hw tower here
      (ih (fun y hy=>all y (List.mem_cons_of_mem _ hy)))
    refine ⟨j,T,jt,fun y hy=>?_⟩
    rcases List.mem_cons.mp hy with rfl|ys
    · exact bt _ xb
    · exact ct y (xc y ys)

include Z hw tower in
theorem gh_norm_micro_pair_at {a b c : M.Domain} (h : GhPairCert J U a b c) :
    GhMicroAt M Q (fun T=>GhPairCert J T a b c) := by
  obtain ⟨au,bu,cu,t,tu,p,pu,X,xu,R,ru,D,du,F,fu,m⟩ := h
  obtain ⟨i,T,edge,sub⟩ := gh_norm_micro_at_finite Z hw tower [a,b,c,t,p,X,R,D,F] (by
    simp only [List.forall_mem_cons]
    exact ⟨au,bu,cu,tu,pu,xu,ru,du,fu,by simp⟩)
  simp only [List.forall_mem_cons] at sub
  obtain ⟨a',b',c',t',p',x',r',d',f',_⟩ := sub
  exact ⟨i,T,edge,a',b',c',t,t',p,p',X,x',R,r',D,d',F,f',m⟩

include Z hw tower in
theorem gh_norm_micro_pair_below (c : M.Domain) :
    GhMicroAt M Q (fun T=>GhPairBelow J U T c) := by
  have one (z : M.Domain) :
      GhMicroAt M Q (fun T=>∀ a b, GhPairCert J U a b z → GhPairCert J T a b z) := by
    by_cases p : ∃ a b, GhPairCert J U a b z
    · obtain ⟨a,b,h⟩ := p
      obtain ⟨i,T,edge,ab⟩ := gh_norm_micro_pair_at Z hw tower h
      refine ⟨i,T,edge,fun d e de => ?_⟩
      obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z h) (gh_pair_cert_ambient Z de)
      exact ab
    obtain ⟨i,ie,_⟩ := hw.1.1
    exact ⟨i,A,tower.zero i ie,fun a b h=>(p ⟨a,b,h⟩).elim⟩
  by_cases p : ∃ a b, GhPairCert J U a b c
  · obtain ⟨a,b,h⟩ := p
    obtain ⟨i,T,edge,⟨D,dt,ua⟩,B,bt,ub⟩ := gh_norm_micro_at_join Z hw tower (one c) (one b)
    refine ⟨i,T,edge,fun d e de=>?_⟩
    obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z h) (gh_pair_cert_ambient Z de)
    exact ⟨gh_pair_cert_up Z dt (ua _ _ h),fun _ _ hit=>gh_pair_cert_up Z bt (ub _ _ hit)⟩
  obtain ⟨i,ie,_⟩ := hw.1.1
  exact ⟨i,A,tower.zero i ie,fun a b h=>(p ⟨a,b,h⟩).elim⟩

include Z hw tower in
theorem gh_norm_micro_pair_table {n H : M.Domain} (nw : M.mem n w) (fn : M.IsSetFunction J H) :
    GhMicroAt M Q (fun T=>∀ i, M.mem i n → ∀ c, Rd_entry_d i c H → GhPairBelow J U T c) := by
  have all : ∀ k, M.mem k w →
      GhMicroAt M Q (fun T=>∀ i, M.mem i k → ∀ c, Rd_entry_d i c H → GhPairBelow J U T c) := by
    apply hw.induction
    · obtainₛ D,d := ⟪k ∈ w | ∃ b T, rd_entry0_sat_l(b,T,Q) ∧
        ∀ i ∈ k, ∀ c, rd_entry0_sat_l(i,c,H) → ghPairBelow_sat_l(U,T,c)⟫ using J
      exact ⟨D,d⟩
    · intro e ee
      exact ⟨e,A,tower.zero e ee,fun i hi => (ee i hi).elim⟩
    intro k _ ih t succ
    have new : GhMicroAt M Q (fun T=>∀ c, Rd_entry_d k c H → GhPairBelow J U T c) := by
      by_cases hit : ∃ c, Rd_entry_d k c H
      · obtain ⟨c,e⟩ := hit
        obtain ⟨i,T,edge,pa⟩ := gh_norm_micro_pair_below Z hw tower c
        exact ⟨i,T,edge,fun d ed=>(fn.2 k c d e ed) ▸ pa⟩
      obtain ⟨e,ee,_⟩ := hw.1.1
      exact ⟨e,A,tower.zero e ee,fun c h=>(hit ⟨c,h⟩).elim⟩
    obtain ⟨i,T,edge,⟨D,dt,aa⟩,B,bt,bb⟩ := gh_norm_micro_at_join Z hw tower ih new
    refine ⟨i,T,edge,fun j jt c jc=>?_⟩
    rcases (succ j).mp jt with jk|eq
    · exact gh_pair_below_up Z dt (aa j jk c jc)
    obtain rfl : j=k := Z.1.eq_of_same_members j k eq
    exact gh_pair_below_up Z bt (bb c jc)
  exact all n nw

#print axioms gh_norm_micro_pair_table
end UltimateL.Intro.RankMarker
