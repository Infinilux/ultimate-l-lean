import UltimateL_WoodinGHNormSuccessorSeparation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite
import YesMetaZFC.SetTheory.CountableChain

/-! Every object of rud(V∪{V}) lies in one actual internally finite
rud-step above V∪{V}. The full omega-run need not be in the successor;
each of its finite initial graphs is. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 750000

structure GhNormMicroTower (w V U A P Q : M.Domain) : Prop where
  base : M.SuccessorOf A V
  function : M.IsSetFunctionFromTo J Q w P
  zero : ∀ e, (∀ z, ¬ M.mem z e) → Rd_entry_d e A Q
  next : ∀ i j X Y, M.SuccessorOf j i → Rd_entry_d i X Q → Rd_entry_d j Y Q → Rd_step_d X Y
  inside : ∀ i X, Rd_entry_d i X Q → M.mem X U ∧ M.TransitiveSet X
  union_eq : ∀ z, M.mem z U ↔ ∃ i X, Rd_entry_d i X Q ∧ M.mem z X
  finite : ∀ n, M.mem n w → ∃ G, M.mem G U ∧ M.IsRestrictionOf J G Q n

include Z in
theorem gh_norm_jensen_micro_tower {w V U : M.Domain} (hw : M.IsOmega w) (tv : M.TransitiveSet V)
    (step : Jh_step_d V U) : ∃ A P Q, GhNormMicroTower Z w V U A P Q := by
  obtain ⟨A,ad,cl⟩ := step
  have spec := rd_closure_spec_l K₁ cl
  have sub := spec.2.1
  have au := rd_succ_closed_l K spec.1 (sub V ad.predecessor_mem) ad
  have ta : M.TransitiveSet A := by
    intro y ya z zy
    rcases (ad y).mp ya with yv|eq
    · exact (ad z).mpr (.inl (tv y yv z zy))
    · exact (ad z).mpr (.inl ((eq z).mp zy))
  obtainₛ P,power := ⟪𝒫(U)⟫
  obtainₛ (point) L,lf,law := ⟪X ∈ P ↦ Y ∈ P | rd_step_sat_l(X,Y)⟫ using J
  case value =>
    intro X xp
    obtain ⟨Y,s⟩ := rd_step_exists_l K X
    have xu := (power X).mp xp
    have yu : M.MemberSubset Y U := by
      intro y yy
      rcases (s y).mp yy with yx|⟨k,a,b,c,ax,bx,cx,go⟩
      · exact xu y yx
      · exact spec.1 k a b c (xu a ax) (xu b bx) (xu c cx) y go
    exact ⟨Y,(power Y).mpr yu,s,fun _ s'=>rd_step_unique_l Z.1 s s'⟩
  obtain ⟨Q,fn,zero,run⟩ := ZFC.iterate_l J Z hw lf ((power A).mpr sub)
  have next i j X Y (s : M.SuccessorOf j i) (ix : Rd_entry_d i X Q) (jy : Rd_entry_d j Y Q) : Rd_step_d X Y :=
    ((law X Y).mp (run i j X Y s ix jy)).2
  have inside i X (ix : Rd_entry_d i X Q) : M.mem X U ∧ M.TransitiveSet X := by
    apply hw.induction (fun i=>∀ X, Rd_entry_d i X Q → M.mem X U ∧ M.TransitiveSet X) ?_ ?_ ?_ i
      (fn.input_mem_of_pairMember ix) X ix
    · obtainₛ D,d := ⟪i ∈ w | ∀ X, rd_entry0_sat_l(i,X,Q) → X ∈ U ∧ Trans(X)⟫
      exact ⟨D,d⟩
    · intro e ee X ex
      have eq := fn.1.2 e A X (zero e ee) ex
      exact eq ▸ ⟨au,ta⟩
    · intro i iw ih j sj Y jy
      obtain ⟨X,_,ix⟩ := fn.2.2 i iw
      obtain ⟨xu,tx⟩ := ih X ix
      have s := next i j X Y sj ix jy
      exact ⟨rd_step_closed_l K spec.1 xu tx s,rd_step_transitive_l Z.1 tx s⟩
  have inc := ZF.cc_increasing_of_successor_l J Z hw fn (fun i j X Y sj ix jy x xx=>(next i j X Y sj ix jy x).mpr (.inl xx))
  have merge {i j X Y} (ix : Rd_entry_d i X Q) (jy : Rd_entry_d j Y Q) :
      ∃ k W, Rd_entry_d k W Q ∧ M.MemberSubset X W ∧ M.MemberSubset Y W := by
    rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem (fn.input_mem_of_pairMember ix))
      ((hw.isOrdinal K).mem (fn.input_mem_of_pairMember jy)) with eq|ij|ji
    · subst j
      have same := fn.1.2 i X Y ix jy
      exact ⟨i,Y,jy,(fun z zx=>same ▸ zx),fun _=>id⟩
    · exact ⟨j,Y,jy,inc i j X Y ij ix jy,fun _=>id⟩
    · exact ⟨i,X,ix,(fun _=>id),inc j i Y X ji jy ix⟩
  obtainₛ C,members := ⟪z ∈ U | ∃ i ∈ w, ∃ X ∈ P, rd_entry0_sat_l(i,X,Q) ∧ z ∈ X⟫
  have eq z : M.mem z C ↔ ∃ i X, Rd_entry_d i X Q ∧ M.mem z X := by
    rw [members]
    exact ⟨fun ⟨_,i,_,X,_,ix,zx⟩=>⟨i,X,ix,zx⟩,fun ⟨i,X,ix,zx⟩=>
      ⟨(power X).mp (fn.output_mem_of_pairMember ix) z zx,i,fn.input_mem_of_pairMember ix,X,fn.output_mem_of_pairMember ix,ix,zx⟩⟩
  have rc : Rd_closed_d C := by
    intro k a b c ac bc cc y go
    obtain ⟨i,X,ix,ax⟩ := (eq a).mp ac
    obtain ⟨j,Y,jy,by'⟩ := (eq b).mp bc
    obtain ⟨l,T,lt,ct⟩ := (eq c).mp cc
    obtain ⟨_,W,ow,xw,yw⟩ := merge ix jy
    obtain ⟨m,D,md,wd,td⟩ := merge ow lt
    obtain ⟨m',sm,mw⟩ := hw.1.2 m (fn.input_mem_of_pairMember md)
    obtain ⟨E,_,me⟩ := fn.2.2 m' mw
    exact (eq y).mpr ⟨m',E,me,(next m m' D E sm md me y).mpr (.inr ⟨k,a,b,c,wd a (xw a ax),wd b (yw b by'),td c ct,go⟩)⟩
  obtain ⟨e,ee,_⟩ := hw.1.1
  have ac : M.MemberSubset A C := fun y ya=>(eq y).mpr ⟨e,A,zero e ee,ya⟩
  have uc := spec.2.2 C rc ac
  refine ⟨A,P,Q,ad,fn,zero,next,inside,fun z=>?_,?_⟩
  · exact ⟨fun zu=>(eq z).mp (uc z zu),fun h=>((members z).mp ((eq z).mpr h)).1⟩
  · intro n nw
    obtainₛ G,res := ⟪Q ↾ n⟫ using J
    have gf := res.isSetFunctionFromTo fn (hw.transitive K n nw)
    have into : M.IsSetFunctionFromTo J G n U := ⟨gf.1,gf.2.1,fun i in'=>by
      obtain ⟨X,_,ix⟩ := gf.2.2 i in'
      exact ⟨X,(inside i X ((res.2 i X).mp ix).2).1,ix⟩⟩
    exact ⟨G,rd_finite_seq_mem_l Z hw spec.1 au nw into,res⟩

#print axioms gh_norm_jensen_micro_tower
end UltimateL.Intro.RankMarker
