import UltimateL_WoodinGHUnionRankImage
import UltimateL_WoodinGHShortCutFamily

/-! Steel, *The Derived Model Theorem*, proof of Lemma 6.4, Case 2,
Claim 1. A self-dual Wadge initial segment cannot be merely a subset
of the single-predicate model without being an element of that model.
The separation selecting the first omitted rank takes place *outside*.
Its result descends by member-fullness, not by separation using the
external pointclass as a parameter on the inside. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
universe u
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l (ZF.modelsKP W)

private theorem strict_across {w R A B : N.Domain} {H : M.Domain}
    (real : Baire_d J w R) (semi : UnaryWadgeSemilinearity w R)
    (compl : ∀ a b, M.mem (e.map a) H → Cm_d R a b → M.mem (e.map b) H)
    (down : ∀ a b, N.MemberSubset a R → M.mem (e.map b) H →
      Reduces (M:=N) w R a b → M.mem (e.map a) H)
    (ar : N.MemberSubset A R) (br : N.MemberSubset B R)
    (ah : M.mem (e.map A) H) (bh : ¬ M.mem (e.map B) H) :
    WadgeStrict w R A B := by
  obtain ⟨I,finite⟩ := ZF.fseq_space_exists_l J W real.1 w
  apply gh_wadge_strict_of_not_reverse W real finite semi ar br
  intro signed
  rcases (gh_signed_iff_either_reduces W real finite br).mp signed with good|neg
  · exact bh (down B A br ah good)
  obtain ⟨C,ac⟩ := cm_exists_l (ZF.modelsKP W) R A
  exact bh (down B C br (compl A C ah ac)
    (reduces_of_flip_compl neg (fun y yr => (ac y).trans (and_iff_right yr))))

include Z W e in
set_option maxHeartbeats 3000000 in
theorem initial_segment_carried {w R P α G : N.Domain} {H : M.Domain}
    (real : Baire_d J w R) (semi : UnaryWadgeSemilinearity w R)
    (rank : RankedWadge w R P α G)
    (contained : M.MemberSubset H (e.map P))
    (compl : ∀ a b, M.mem (e.map a) H → Cm_d R a b → M.mem (e.map b) H)
    (down : ∀ a b, N.MemberSubset a R → M.mem (e.map b) H →
      Reduces (M:=N) w R a b → M.mem (e.map a) H) :
    ∃ H₀ : N.Domain, e.map H₀ = H := by
  classical
  by_cases all : M.MemberSubset (e.map P) H
  · exact ⟨P,Z.1.eq_of_same_members _ _ (fun x => ⟨all x,contained x⟩)⟩
  obtain ⟨X,xP,xH⟩ : ∃ X, M.mem X (e.map P) ∧ ¬ M.mem X H := by
    apply Classical.byContradiction
    intro no
    exact all fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩
  obtain ⟨X',hx,rfl⟩ := (e.full P X).mp xP
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  let f := e.map G
  let α' := e.map α
  let P' := e.map P
  obtainₛ Bad,bad := ⟪i ∈ α' | ∃ X ∈ P', rd_entry0_sat_l(X,i,f) ∧ X ∉ H⟫
  obtain ⟨j,ja,xj⟩ := rank.2.2.1.2.1 _ hx
  have eb := (bad (e.map j)).mpr ⟨e.mem.mpr ja,e.map X',e.mem.mpr hx,(entry _ _ _).mp xj,xH⟩
  obtain ⟨k,kb,min⟩ := KP.mem_minimal_exists_d K ⟨_,eb⟩
  obtain ⟨ka,B,bp,bk,bH⟩ := (bad k).mp kb
  obtain ⟨k',kk,rfl⟩ := (e.full α k).mp ka
  obtain ⟨B',bb,rfl⟩ := (e.full P B).mp bp
  have bk' := (entry _ _ _).mpr bk
  let hZF := W
  obtainₛ H₀,read := ⟪a ∈ P | ∃ i ∈ k', rd_entry0_sat_l(a,i,G)⟫
  refine ⟨H₀,Z.1.eq_of_same_members _ _ fun x => ⟨?_,?_⟩⟩
  · intro xh
    obtain ⟨a,ah,rfl⟩ := (e.full H₀ x).mp xh
    obtain ⟨ap,i,ik,ai⟩ := (read a).mp ah
    apply Classical.byContradiction
    intro no
    have bad' := (bad (e.map i)).mpr ⟨e.mem.mpr (rank.2.1.transitive _ kk _ ik),
      e.map a,e.mem.mpr ap,(entry _ _ _).mp ai,no⟩
    exact min _ bad' (e.mem.mpr ik)
  · intro xh
    obtain ⟨a,ap,rfl⟩ := (e.full P x).mp (contained x xh)
    obtain ⟨i,ia,ai⟩ := rank.2.2.1.2.1 _ ap
    have lt := strict_across W e real semi compl down ((rank.1 _).mp ap) ((rank.1 _).mp bb) xh bH
    exact e.mem.mpr ((read _).mpr ⟨ap,i,(rank.2.2.2.2 _ ap _ bb _ ia _ kk ai bk').mp lt,ai⟩)

#print axioms initial_segment_carried
end UltimateL.Intro.RankMarker.SteelCaseTwo
