import UltimateL_WoodinGHLarsonFairRun

/-! The last play in the strong-code argument has a single actual
countable range, already closed under the alleged II strategy.
At I's turns enumerate that range, and at II's turns follow the
unchanged strategy. The result does not obtain the closed range. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonClosedMove / ghLarsonClosedMove_m (w X O F σ h p) in M using J :=
  ⟪∃ n ∈ w, Fn0_d(n,X,h) ∧
    ((n ∈ O ∧ rd_entry0_sat_l(n,p,F)) ∨
     (n ∉ O ∧ rd_entry0_sat_l(h,p,σ)))⟫

include Z in
theorem gh_larson_closed_range_play {w X D H H₀ O F σ : M.Domain}
    (hw : M.IsOmega w) (words : Fseq_space_d J w X H)
    (hist : M.MemberSubset H H₀) (turns : M.MemberSubset O w)
    (enum : M.IsSetFunctionFromTo J F O X) (onto : M.IsSetSurjectiveOnto J F O X)
    (strat : M.IsSetFunctionFromTo J σ H₀ D)
    (closed : ∀ h, M.mem h H → ∀ p, Rd_entry_d h p σ → M.mem p X) :
    ∃ y, M.IsSetFunctionFromTo J y w X ∧
      (∀ i p, M.mem i O → (Rd_entry_d i p y ↔ Rd_entry_d i p F)) ∧
      (∀ i, M.mem i w → ¬ M.mem i O → ∀ h, M.IsRestrictionOf J h y i →
        ∀ p, Rd_entry_d i p y → Rd_entry_d h p σ) ∧
      ∀ p, (∃ i, M.mem i w ∧ Rd_entry_d i p y) ↔ M.mem p X := by
  classical
  have unique h p q (hp : GhLarsonClosedMove w X O F σ h p)
      (hq : GhLarsonClosedMove w X O F σ h q) : p = q := by
    obtain ⟨i,_,hi,pi⟩ := hp
    obtain ⟨j,_,hj,qj⟩ := hq
    obtain rfl := hi.domain_eq_l Z.1 hj
    rcases pi with ⟨it,pf⟩|⟨it,ps⟩
    · rcases qj with ⟨_,qf⟩|⟨no,_⟩
      · exact enum.1.2 _ _ _ pf qf
      · exact (no it).elim
    · rcases qj with ⟨yes,_⟩|⟨_,qs⟩
      · exact (it yes).elim
      · exact strat.1.2 _ _ _ ps qs
  obtainₛ U,uf,read :=
    ⟪h ∈ H ↦ p ∈ X | GhLarsonClosedMove(w,X,O,F,σ,h,p)⟫ using J
  case total =>
    intro h hh
    obtain ⟨i,iw,hi⟩ := (words h).mp hh
    have fn := fn0_of_function_l K hi
    by_cases io : M.mem i O
    · obtain ⟨p,_,pf⟩ := enum.2.2 i io
      have hp : GhLarsonClosedMove w X O F σ h p := ⟨i,iw,fn,.inl ⟨io,pf⟩⟩
      exact ⟨p,hp⟩
    · obtain ⟨p,_,ps⟩ := strat.2.2 h (hist h hh)
      have hp : GhLarsonClosedMove w X O F σ h p := ⟨i,iw,fn,.inr ⟨io,ps⟩⟩
      exact ⟨p,hp⟩
  case bound =>
    rintro h p hh ⟨_,_,_,reply⟩
    exact reply.elim (fun a => enum.output_mem_of_pairMember a.2) (fun a => closed h hh p a.2)
  obtain ⟨y,yf,run⟩ := gh_larson_run_of_move_table Z hw words uf
  have rule i p (iw : M.mem i w) (ip : Rd_entry_d i p y) :
      (M.mem i O ∧ Rd_entry_d i p F) ∨
      (¬ M.mem i O ∧ ∀ h, M.IsRestrictionOf J h y i → Rd_entry_d h p σ) := by
    obtain ⟨h,hh⟩ := ZF.exists_restriction Z J y i
    have hf := hh.isSetFunctionFromTo yf ((hw.isOrdinal K).transitive.memberSubset iw)
    obtain ⟨_,j,jw,jf,disj⟩ := (read h p).mp (run i iw h hh p ip)
    obtain rfl := (fn0_of_function_l K hf).domain_eq_l Z.1 jf
    rcases disj with yes|⟨off,reply⟩
    · exact .inl yes
    · exact .inr ⟨off,fun h' hh' => ((hh.eq Z.1 hh') ▸ reply)⟩
  have even i p (io : M.mem i O) : Rd_entry_d i p y ↔ Rd_entry_d i p F := by
    constructor
    · intro ip
      exact ((rule i p (turns i io) ip).resolve_right fun h => h.1 io).2
    · intro ip
      obtain ⟨q,_,iq⟩ := yf.2.2 i (turns i io)
      have fq := ((rule i q (turns i io) iq).resolve_right fun h => h.1 io).2
      exact (enum.1.2 i q p fq ip) ▸ iq
  refine ⟨y,yf,even,?_,?_⟩
  · intro i iw off h hr p ip
    exact ((rule i p iw ip).resolve_left fun a => off a.1).2 h hr
  · intro p
    constructor
    · rintro ⟨_,_,entry⟩
      exact yf.output_mem_of_pairMember entry
    · intro px
      obtain ⟨i,io,ip⟩ := onto p px
      exact ⟨i,turns i io,(even i p io).mpr ip⟩

#print axioms gh_larson_closed_range_play
end UltimateL.Intro.RankMarker
