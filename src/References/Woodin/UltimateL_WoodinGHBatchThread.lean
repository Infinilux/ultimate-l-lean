import UltimateL_WoodinGHBatchProjection

/-! A thread must meet the actual ranges of the row maps. Along a
fixed real, read one occurrence of each of its prefixes. This only
uses dependent choice inside the model. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {ω P Q B e N κ I C F p l A a i y t n U : M.Domain}
  (wk : M.mem ω κ) (pair : M.IsCartesianProduct J Q ω P)
  (inj : M.IsSetInjectionFromTo J e Q B) (schedule : GhSchedule (M := M) ω N)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
variable {D L E s f X : M.Domain} (hw : M.IsOmega ω)
  (reg : M.IsRegularCardinal J κ) (weak : GhWeakPartition Z ω κ)
  (ord : M.IsOrdinal B) (bk : M.mem B κ)
  (sources : ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω B D U κ s X)
variable (maps : ∀ s f, Rd_entry_d s f E ↔ M.mem s I ∧ GhBatchMap Z ω P Q e N B D U κ F p s f)
  (data : GhAssignments Z ω κ p I L E)

set_predicate GhImageTest / ghImageTest_m (ω x E M₀ n A) in M :=
  ⟪(∃ V, rd_entry0_sat_l(n,V,M₀) ∧ A ∈ V) ∧ ∃ s f, Fn0_d(n,ω,s) ∧ s ⊆ x ∧
    rd_entry0_sat_l(s,f,E) ∧ ∀ b ∈ A, ∃ a, rd_entry0_sat_l(a,b,f)⟫

variable {x M₀ F₀ : M.Domain} (dc : Dc_d J ω)
    (table : ∀ s V, Rd_entry_d s V F₀ ↔ M.mem s I ∧ GhClubRow (M := M) ω κ p L E s V)
    (read : ∀ n V, Rd_entry_d n V M₀ ↔ M.mem n ω ∧ PrefixMeasureRow_d ω x F₀ n V)

def GhApprox (ω P Q e N κ F p B D U x z : M.Domain) : Prop :=
  ∀ l, M.mem l ω → ∃ s A R X a b, Fn0_d l ω s ∧ M.MemberSubset s x ∧
    GhStage (M := M) ω B D U κ l s A R X ∧ GhCorrect (M := M) ω κ A R a ∧
    GhBatchWord Z ω P Q e N κ F p l A a b ∧ M.MemberSubset b z

include hw reg data dc table read maps in
set_option maxHeartbeats 650000 in
theorem gh_approx_thread {V₀ : M.Domain} (fn : Fn0_d I V₀ F₀) (xf : Fn0_d ω ω x)
    (joint : GhJointThread (M := M) ω p M₀) :
    ∃ z, Fn0_d ω p z ∧ GhApprox Z ω P Q e N κ F p B D U x z := by
  let φ : BinarySchema 4 := ⟨closedₛ ghImageTest_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [ω,x,E,M₀].get i,fun _ => ω⟩
  have sat m A : φ.denote ρ m A ↔ GhImageTest ω x E M₀ m A := by
    simp only [φ,schema_read,ghImageTest_sat_l Z.1]
    rfl
  obtain ⟨V,H,hf,h⟩ := gh_countable_collect Z hw dc φ ρ (by
    intro m mw
    obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) mw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc
    obtain ⟨W,_,sw⟩ := fn.2.1 s ((data.indices s).mpr ⟨m,mw,sf⟩)
    have mw' := (read m W).mpr ⟨mw,s,fn0_of_function_l K sf,sx,sw⟩
    obtain ⟨n,nw,X,f,Y,sn,sa,st,yw,im⟩ := ((table s W).mp sw).2
    have ff := data.values s n X f Y nw sn sa st yw
    obtainₛ A,law := ⟪b ∈ Y | ∃ a, rd_entry0_sat_l(a,b,f)⟫
    exact ⟨A,(sat m A).mpr ⟨⟨W,mw',(im A).mpr
      ⟨fun b hb => ((law b).mp hb).1,κ,oc_self_club_l reg.isLimitOrdinal,
        fun a _ _ b ab => (law b).mpr ⟨(ff.bound_l ab).2,a,ab⟩⟩⟩,
      s,f,fn0_of_function_l K sf,sx,st,fun b hb => ((law b).mp hb).2⟩⟩)
  obtain ⟨z,zf,cut⟩ := joint V H hf (fun n A na => ((sat n A).mp (h n A na)).1)
  refine ⟨z,zf,?_⟩
  intro l lw
  obtain ⟨D',_,ld⟩ := hf.2.1 l lw
  obtain ⟨b,bd,_,bz⟩ := cut l D' ld
  obtain ⟨_,s,f,sf,sx,st,hit⟩ := (sat l D').mp (h l D' ld)
  obtain ⟨a,ab⟩ := hit b bd
  obtain ⟨_,j,_,sj,A,R,X,stage,enc⟩ := (maps s f).mp st
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sj).2.1
  obtain ⟨ax,good⟩ := (gh_batch_read Z enc).mp ab
  exact ⟨s,A,R,X,a,b,sf,sx,stage,(stage.2.2 a).mp ax,good,bz⟩

set_predicate GhSeen / ghSeen_m (ω y N z n a) in M :=
  ⟪∃ i ∈ ω, ∃ t, Fn0_d(n,ω,t) ∧ t ⊆ y ∧ rd_entry0_sat_l(i,t,N) ∧ rd_entry0_sat_l(i,a,z)⟫

include hw dc schedule in
theorem gh_seen_labels {z : M.Domain} (yf : Fn0_d ω ω y) (zf : Fn0_d ω p z) :
    ∃ Y h, Fn0_d ω Y h ∧ ∀ n a, Rd_entry_d n a h → GhSeen ω y N z n a := by
  let φ : BinarySchema 4 := ⟨closedₛ ghSeen_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [ω,y,N,z].get i,fun _ => ω⟩
  have sat m a : φ.denote ρ m a ↔ GhSeen ω y N z m a := by
    simp only [φ,schema_read,ghSeen_sat_l Z.1]
    rfl
  obtain ⟨Y,h,hf,test⟩ := gh_countable_collect Z hw dc φ ρ (by
    intro n nw
    obtain ⟨t,tf,tc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K yf) nw
    obtain ⟨i,iw,it⟩ := schedule.2.2.2 n t nw (fn0_of_function_l K tf)
    obtain ⟨a,_,ia⟩ := zf.2.1 i iw
    exact ⟨a,(sat n a).mpr ⟨i,iw,t,fn0_of_function_l K tf,
      (ds_restrict_iff_l J tf (fn0_function_l K yf).1).mp tc,it,ia⟩⟩)
  exact ⟨Y,h,hf,fun n a na => (sat n a).mp (test n a na)⟩


include Z hw in
theorem gh_later {j : M.Domain} (iw : M.mem i ω) (jw : M.mem j ω) :
    ∃ l, M.mem l ω ∧ M.mem i l ∧ M.mem j l := by
  have ow := hw.isOrdinal K
  rcases KP.ordinal_trichotomy_l K (ow.mem iw) (ow.mem jw) with h|h|h
  · obtain ⟨l,sl,lw⟩ := hw.1.2 i iw
    exact ⟨l,lw,sl.predecessor_mem,h ▸ sl.predecessor_mem⟩
  · obtain ⟨l,sl,lw⟩ := hw.1.2 j jw
    exact ⟨l,lw,(sl i).mpr (.inl h),sl.predecessor_mem⟩
  · obtain ⟨l,sl,lw⟩ := hw.1.2 i iw
    exact ⟨l,lw,sl.predecessor_mem,(sl j).mpr (.inl h)⟩

include schedule tab in
theorem gh_read_packed {z b c V : M.Domain} (zf : Fn0_d ω p z)
    (enc : GhBatchWord Z ω P Q e N κ F p l A a b) (bz : M.MemberSubset b z)
    (il : M.mem i l) (it : Rd_entry_d i t N) (ic : Rd_entry_d i c z)
    (tf : Fn0_d n ω t) (tv : Rd_entry_d t V F) :
    ∃ f, GhPackedPad Z ω n P Q e t A a f ∧ GhLabel n P κ V f c := by
  obtain ⟨d,_,id'⟩ := enc.1.2.1 i il
  have iz : Rd_entry_d i d z := id'.elim fun r h => ⟨r,h.1,bz r h.2⟩
  obtain rfl := (fn0_function_l K zf).1.2 i c d ic iz
  obtain ⟨_,u,m,W,g,iu,uf,uw,h⟩ := (enc.2 i c).mp id'
  obtain rfl := schedule.2.1 _ _ _ it iu
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K tf).2.1 (fn0_function_l K uf).2.1
  obtain rfl := (fn0_function_l K tab).1.2 _ _ _ tv uw
  exact ⟨g,h⟩

#print axioms gh_approx_thread
#print axioms gh_seen_labels
#print axioms gh_later
#print axioms gh_read_packed
end UltimateL.Intro.RankMarker
