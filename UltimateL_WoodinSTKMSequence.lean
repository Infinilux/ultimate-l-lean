import UltimateL_WoodinSTKMSquare

/-! Use internal dependent choice only at one fixed missing terminal
rank. The side length of the nth observation is exactly n, including
for the nonstandard indices of the model. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R Q H D B X Y f α n m h s t a b c i j L P d e : M.Domain}


structure GhKMSequence (w Q H B X Y f a P L : M.Domain) : Prop where
  seq : M.IsSetFunctionFromTo J L w P
  live : ∀ n s, Rd_entry_d n s L → GhKMEnd (M:=M) w Q H B X Y f s a
  side : ∀ n s, Rd_entry_d n s L → Fn0_d n H s
  mono : ∀ n m s t, M.mem n m → Rd_entry_d n s L → Rd_entry_d m t L → GhKMExt (M:=M) s t

include Z in
private theorem gh_km_ext_mono (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo J L w P)
    (side : ∀ n s, Rd_entry_d n s L → Fn0_d n H s)
    (step : ∀ n m s t, M.SuccessorOf m n → Rd_entry_d n s L → Rd_entry_d m t L →
      GhKMNext (M:=M) w H s t) :
    ∀ m, M.mem m w → ∀ n s t, M.mem n m → Rd_entry_d n s L → Rd_entry_d m t L →
      GhKMExt (M:=M) s t := by
  apply hw.induction (fun m => ∀ n s t, M.mem n m → Rd_entry_d n s L → Rd_entry_d m t L →
    GhKMExt (M:=M) s t)
  · obtainₛ D,g := ⟪m ∈ w | ∀ n s t, n ∈ m → rd_entry0_sat_l(n,s,L) →
      rd_entry0_sat_l(m,t,L) → GhKMExt(s,t)⟫
    exact ⟨D,g⟩
  · intro o zero n _ _ h
    exact (zero n h).elim
  intro m mw ih r mr n s t nr ns rt
  obtain ⟨u,_,mu⟩ := fn.2.2 m mw
  have ut := (step m r u t mr mu rt).1
  rcases (mr n).mp nr with nm|eq
  · have su := ih n s u nm ns mu
    intro i d e id' ie
    have im := ((hw.isOrdinal K).mem mw).transitive n nm i ((side n s ns).bound_l id').1
    obtain ⟨v,_,iv⟩ := (side m u mu).2.1 i im
    exact fun q hq => ut i v e iv ie q (su i d v id' iv q hq)
  obtain rfl := Z.1.eq_of_same_members n m eq
  obtain rfl := fn.1.2 n s u ns mu
  exact ut

theorem gh_km_missing_sequence (edges : GhKMEdges Z w R Q B X Y f α)
    (dc : Dc_d J w) (space : Fseq_space_d J w Q H) (ss : Fseq_space_d J w H D)
    (ha : M.mem a α)
    (more : ∀ s, M.mem s D → GhKMEnd (M:=M) w Q H B X Y f s a →
      ∃ b, M.mem a b ∧ GhKMEnd (M:=M) w Q H B X Y f s b) :
    ∃ P L, GhKMSequence Z w Q H B X Y f a P L := by
  have hw := edges.omega
  obtainₛ P,pool := ⟪s ∈ D | GhKMEnd(w,Q,H,B,X,Y,f,s,a)⟫
  obtainₛ G,_rel,graph := ⟪s,t ∈ P | GhKMNext(w,H,s,t)⟫ using J
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨x,_,xa⟩ := edges.onto a ha
  have os := gh_empty_word empty H
  have oh := gh_empty_word empty B
  have start : M.mem o P := by
    refine (pool o).mpr ⟨(ss o).mpr ⟨o,ow,fn0_function_l K os⟩,
      o,ow,os,x,o,xa,oh,⟨?_,?_⟩,?_⟩
    · intro i _ _ _ _ ib
      exact (empty i (oh.bound_l ib).1).elim
    · intro i _ _ ib
      exact (empty i (oh.bound_l ib).1).elim
    intro i _ _ id'
    exact (empty i (os.bound_l id').1).elim
  have serial s (sp : M.mem s P) : ∃ t, M.mem t P ∧ Rd_entry_d s t G := by
    obtain ⟨sd,end'⟩ := (pool s).mp sp
    obtain ⟨b,ab,high⟩ := more s sd end'
    obtain ⟨t,yt,st⟩ := gh_km_extend Z edges space ha ab high
    obtain ⟨_,m,_,mw,_,_,tf⟩ := st.2
    have tp := (pool t).mpr ⟨(ss t).mpr ⟨m,mw,fn0_function_l K tf⟩,yt⟩
    exact ⟨t,tp,(graph s t).mpr ⟨sp,tp,st⟩⟩
  obtain ⟨L,lf,first,succ⟩ := dc P G o start serial
  have step n m s t (nm : M.SuccessorOf m n) (ns : Rd_entry_d n s L) (mt : Rd_entry_d m t L) :=
    ((graph s t).mp (succ n m s t nm ns mt)).2.2
  have size : ∀ n, M.mem n w → ∀ s, Rd_entry_d n s L → Fn0_d n H s := by
    apply hw.induction (fun n => ∀ s, Rd_entry_d n s L → Fn0_d n H s)
    · obtainₛ I,cut := ⟪n ∈ w | ∀ s, rd_entry0_sat_l(n,s,L) → Fn0_d(n,H,s)⟫
      exact ⟨I,cut⟩
    · intro z zero s zs
      obtain rfl := Z.1.eq_of_empty_l zero empty
      obtain rfl := lf.1.2 z s z zs (first z zero)
      exact os
    intro n nw ih m nm t mt
    obtain ⟨s,_,ns⟩ := lf.2.2 n nw
    obtain ⟨k,l,_,_,kl,sf,tf⟩ := (step n m s t nm ns mt).2
    obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K (ih s ns)).2.1
      (fn0_function_l K sf).2.1
    obtain rfl := Structure.SuccessorOf.eq Z.1 nm kl
    exact tf
  have side n s (ns : Rd_entry_d n s L) := size n (lf.input_mem_of_pairMember ns) s ns
  exact ⟨P,L,lf,fun _ s ns => ((pool s).mp (lf.output_mem_of_pairMember ns)).2,side,
    fun n m s t nm ns mt => gh_km_ext_mono Z hw lf side step m
      (lf.input_mem_of_pairMember mt) n s t nm ns mt⟩

#print axioms gh_km_missing_sequence
end UltimateL.Intro.RankMarker
