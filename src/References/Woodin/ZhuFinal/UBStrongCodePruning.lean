import UBStrongCodeDeadRank
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

include Z in
/-- The complement of the actual least-dead-rank table is pruned for
every requested index, not merely has some successor. Otherwise add
a genuine new dead leaf at rank γ. -/
theorem vp_dead_complement_pruned {T L E Y γ r : M.Domain}
    (cert : VpDeadCert T L E Y γ r)
    (killed : ∀ u,M.mem u Y ↔ ∃ a,VpDeadRank T L E u a) :
    ∀ u,M.mem u T → ¬ M.mem u Y → ∀ i,M.mem i L →
      ∃ v,M.mem v T ∧ ¬ M.mem v Y ∧ VpHere E u i v := by
  intro u ut uy i iL
  apply Classical.byContradiction
  intro no
  have blocked v (vt : M.mem v T) (uv : VpHere E u i v) : M.mem v Y := by
    apply Classical.byContradiction
    intro nv
    exact no ⟨v,vt,nv,uv⟩
  obtain ⟨Y',ins⟩ := KP.exists_insert K Y u
  obtain ⟨δ,ord,succ⟩ := KP.ordinal_successor_l K cert.2.1
  obtain ⟨p,pair⟩ := J.total u γ
  obtain ⟨r',fr⟩ := KP.exists_insert K r p
  have read a b : Rd_entry_d a b r' ↔ Rd_entry_d a b r ∨ a=u ∧ b=γ := by
    constructor
    · rintro ⟨q,ab,qr⟩
      rcases (fr q).mp qr with old|eq
      · exact .inl ⟨q,ab,old⟩
      · exact .inr (J.injective (eq ▸ ab) pair)
    · rintro (⟨q,ab,qr⟩|⟨rfl,rfl⟩)
      · exact ⟨q,ab,(fr q).mpr (.inl qr)⟩
      · exact ⟨p,pair,(fr p).mpr (.inr rfl)⟩
  have fn := fn0_function_l K cert.2.2.1
  have fn' : Fn0_d Y' δ r' := by
    refine ⟨?_,?_,?_⟩
    · intro q qr
      rcases (fr q).mp qr with old|rfl
      · obtain ⟨a,ay,b,bγ,ab⟩ := cert.2.2.1.1 q old
        exact ⟨a,(ins a).mpr (.inl ay),b,(succ b).mpr (.inl bγ),ab⟩
      · exact ⟨u,(ins u).mpr (.inr rfl),γ,succ.predecessor_mem,pair⟩
    · intro a ay
      rcases (ins a).mp ay with old|ea
      · obtain ⟨b,bγ,ab⟩ := cert.2.2.1.2.1 a old
        exact ⟨b,(succ b).mpr (.inl bγ),(read a b).mpr (.inl ab)⟩
      · exact ⟨γ,succ.predecessor_mem,(read a γ).mpr (.inr ⟨ea,rfl⟩)⟩
    · intro a ay b bδ c cδ ab ac
      rcases (read a b).mp ab with old|⟨eq,eab⟩
      · rcases (read a c).mp ac with old'|⟨eq,eac⟩
        · exact fn.1.2 a b c old old'
        · exact (uy (eq ▸ fn.input_mem_of_pairMember old)).elim
      · rcases (read a c).mp ac with old'|⟨eq',eac⟩
        · exact (uy (eq ▸ fn.input_mem_of_pairMember old')).elim
        · exact eab.trans eac.symm
  have cert' : VpDeadCert T L E Y' δ r' := by
    refine ⟨fun a ay=>(ins a).mp ay |>.elim (cert.1 a) (fun h=>h.symm ▸ ut),ord,fn',?_⟩
    intro a ay b ab
    rcases (read a b).mp ab with old|⟨rfl,rfl⟩
    · obtain ⟨j,jL,h⟩ := cert.2.2.2 a (fn.input_mem_of_pairMember old) b old
      exact ⟨j,jL,fun v vt rel=>(h v vt rel).imp fun c h=>⟨(read v c).mpr (.inl h.1),h.2⟩⟩
    · refine ⟨i,iL,fun v vt rel=>?_⟩
      obtain ⟨b,bγ,vb⟩ := fn.2.2 v (blocked v vt rel)
      exact ⟨b,(read v b).mpr (.inl vb),bγ⟩
  exact uy ((killed u).mpr ⟨γ,Y',δ,r',cert',(read u γ).mpr (.inr ⟨rfl,rfl⟩)⟩)

include Z in
theorem vp_pruning_rank_dichotomy (T L E : M.Domain) :
    ∃ Y γ r,VpDeadCert T L E Y γ r ∧
      (∀ u,M.mem u Y ↔ ∃ a,VpDeadRank T L E u a) ∧
      (∀ u a,Rd_entry_d u a r ↔ VpLeastDeadRank T L E u a) ∧
      (∀ u,M.mem u T → ¬ M.mem u Y → ∀ i,M.mem i L →
        ∃ v,M.mem v T ∧ ¬ M.mem v Y ∧ VpHere E u i v) := by
  obtain ⟨Y,γ,r,cert,killed,read⟩ := vp_dead_min_table Z T L E
  exact ⟨Y,γ,r,cert,killed,read,vp_dead_complement_pruned Z cert killed⟩

#print axioms vp_dead_complement_pruned
#print axioms vp_pruning_rank_dichotomy
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
