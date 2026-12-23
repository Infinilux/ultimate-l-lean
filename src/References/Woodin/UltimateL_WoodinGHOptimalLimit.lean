import UltimateL_WoodinGHOptimalAgreement

/-! Reading an OD table from all finite stages. Repetitions in
the enumeration are allowed. The ordinal sequence is read in parallel. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w N H D β I p W F G t u i j : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (enum : GhEnumeration (M := M) w N)
    (ob : M.IsOrdinal β) (op : M.IsOrdinal p)
    (bij : M.IsSetBijectionFromTo J H D β)
    (ok : ∀ F t, Rd_entry_d F t W → Fn0_d I D F ∧ Fn0_d w p t)

    (ne : ∃ F t, Rd_entry_d F t W) (ow : Od_d W) (on' : Od_d N) (oh : Od_d H)

set_predicate GhChosenRow / ghChosenRow_m (w W N H s U) in M :=
  ⟪∃ j ∈ w, ∃ i ∈ j, rd_entry0_sat_l(i,s,N) ∧ ∃ F t, GhOptimal(W,N,H,j,F,t) ∧ rd_entry0_sat_l(s,U,F)⟫

set_predicate GhChosenRank / ghChosenRank_m (w W N H i a) in M :=
  ⟪∃ j ∈ w, i ∈ j ∧ ∃ F t, GhOptimal(W,N,H,j,F,t) ∧ rd_entry0_sat_l(i,a,t)⟫

include hw idx enum ob op bij ok ne ow on' oh in
set_option maxHeartbeats 1000000 in
theorem gh_optimal_table :
    ∃ A, Od_d A ∧ Fn0_d I D A ∧ ∀ s U, Rd_entry_d s U A ↔ M.mem s I ∧
      GhChosenRow (M := M) w W N H s U := by
  have ord := hw.isOrdinal K
  have all := gh_optimal_stages Z hw (gh_lookup Z idx enum) ob op bij.1 ok ne
  let φ : BinarySchema 4 := ⟨closedₛ ghChosenRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [w,W,N,H].get i,fun _ => w⟩
  have total s (si : M.mem s I) : ∃ U, GhChosenRow (M := M) w W N H s U := by
    obtain ⟨k,kw,sf⟩ := (idx s).mp si
    obtain ⟨i,iw,is'⟩ := enum.2.2.2 k s kw (fn0_of_function_l K sf)
    obtain ⟨j,h,jw⟩ := hw.1.2 i iw
    obtain ⟨F,t,best⟩ := all j jw
    obtain ⟨U,_,su⟩ := (ok F t best.1).1.2.1 s si
    exact ⟨U,j,jw,i,h.predecessor_mem,is',F,t,best,su⟩
  have uniq s (_ : M.mem s I) U V (a : GhChosenRow (M := M) w W N H s U)
      (b : GhChosenRow (M := M) w W N H s V) : U = V := by
    obtain ⟨j,jw,i,ij,is',F,t,h,su⟩ := a
    obtain ⟨l,lw,k,kl,ks,G,u,g,sv⟩ := b
    obtain ⟨m,mw,jm,lm⟩ := gh_max_nat Z ord jw lw
    obtain ⟨A,y,best⟩ := all m mw
    have first := (gh_optimal_entries Z hw (gh_lookup Z idx enum) bij.1 ok jw mw h best ij (jm i ij)).1 s is' U
    have last := (gh_optimal_entries Z hw (gh_lookup Z idx enum) bij.1 ok lw mw g best kl (lm k kl)).1 s ks V
    exact (fn0_function_l K (ok A y best.1).1).1.2 _ _ _ (first.mp su) (last.mp sv)
  have oi := gh_words_od Z hw (od_ordinal_l Z ord) idx
  obtain ⟨B,A,af,oa,read⟩ := gh_table Z φ hw ρ (GhChosenRow (M := M) w W N H) (by
    intro s U
    simp only [φ,schema_eval,ghChosenRow_sat_l Z.1]
    rfl) oi (Fin.cases (od_ordinal_l Z ord) (Fin.cases ow (Fin.cases on'
      (Fin.cases oh (fun i => i.elim0))))) total uniq
  have bound s U (su : Rd_entry_d s U A) : M.mem U D := by
    obtain ⟨_,_,_,_,_,F,t,h,e⟩ := ((read s U).mp su).2
    exact ((ok F t h.1).1.bound_l e).2
  refine ⟨A,oa,⟨?_,?_,fun _ _ _ _ _ _ => (fn0_function_l K af).1.2 _ _ _⟩,read⟩
  · intro d da
    obtain ⟨s,si,U,_,pair⟩ := af.1 d da
    exact ⟨s,si,U,bound s U ⟨d,pair,da⟩,pair⟩
  · intro s si
    obtain ⟨U,_,su⟩ := af.2.1 s si
    exact ⟨U,bound s U su,su⟩

variable (scan : GhSlotScan (M := M) w I N) (inj : M.IsSetInjectionFromTo J H D β)

include hw scan ob op inj ok ne in
theorem gh_optimal_ranks :
    ∃ y, Fn0_d w p y ∧ ∀ i a, Rd_entry_d i a y ↔ M.mem i w ∧ GhChosenRank (M := M) w W N H i a := by
  have all := gh_optimal_stages Z hw scan ob op inj ok ne
  obtainₛ (point) y,yf,read := ⟪i ∈ w ↦ a ∈ p | GhChosenRank(w,W,N,H,i,a)⟫ using J
  case value =>
    intro i iw
    obtain ⟨j,h,jw⟩ := hw.1.2 i iw
    obtain ⟨F,t,best⟩ := all j jw
    obtain ⟨a,ap,ia⟩ := (ok F t best.1).2.2.1 i iw
    refine ⟨a,ap,⟨j,jw,h.predecessor_mem,F,t,best,ia⟩,?_⟩
    rintro b ⟨l,lw,il,G,u,g,ib⟩
    have same := (gh_optimal_entries Z hw scan inj ok jw lw best g h.predecessor_mem il).2 b
    exact (fn0_function_l K (ok F t best.1).2).1.2 _ _ _ ia (same.mpr ib)
  exact ⟨y,fn0_of_function_l K yf,read⟩

#print axioms gh_optimal_table
#print axioms gh_optimal_ranks
end UltimateL.Intro.RankMarker
