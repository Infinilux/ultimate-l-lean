import UltimateL_WoodinGHMartinNormPreorder
import YesMetaZFC.SetTheory.Ord.OrderType

/-! The actual quotient ordinal and its surjective rank map on good codes.
Lower sections replace equivalence classes, so no choice of representatives
is used. The rank compares exactly the true II winning relation in G(u;α,β). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMSLower / ghMSLower_m (B W a c) in M :=
  ⟪∀ b, b ∈ c ↔ b ∈ B ∧ rd_entry0_sat_l(b,a,W)⟫

include Z in
private theorem ms_collapse {B W : M.Domain}
    (total : ∀ a b, M.mem a B → M.mem b B → Rd_entry_d a b W ∨ Rd_entry_d b a W)
    (trans : ∀ a b c, M.mem a B → M.mem b B → M.mem c B →
        Rd_entry_d a b W → Rd_entry_d b c W → Rd_entry_d a c W)
    (least : ∀ S, M.MemberSubset S B → (∃ a, M.mem a S) →
      ∃ a, M.mem a S ∧ ∀ b, M.mem b S → Rd_entry_d a b W) :
    ∃ ζ Y, M.IsOrdinal ζ ∧ Fn0_d B ζ Y ∧ (∀ i, M.mem i ζ → ∃ a, Rd_entry_d a i Y) ∧
      ∀ a b i j, Rd_entry_d a i Y → Rd_entry_d b j Y → (Rd_entry_d a b W ↔ M.MemberSubset i j) := by
  obtain ⟨Power,pow⟩ := ZF.exists_powerSet Z B
  obtainₛ F,ff,fr := ⟪a ∈ B ↦ c ∈ Power | c ∈ Power ∧ GhMSLower(B,W,a,c)⟫ using J
  case total =>
    intro a _
    obtainₛ c,cr := ⟪b ∈ B | rd_entry0_sat_l(b,a,W)⟫
    exact ⟨c,(pow c).mpr (fun b bc => ((cr b).mp bc).1),cr⟩
  case unique =>
    rintro a _ c d ⟨_,cp⟩ ⟨_,dp⟩
    exact Z.1.eq_of_same_members c d (fun b => (cp b).trans (dp b).symm)
  obtain ⟨Q,qr⟩ := ZF.exists_range_of_setFunction Z J ff.1 ff.2.1
  have rep c (cq : M.mem c Q) : ∃ a, M.mem a B ∧ Rd_entry_d a c F := by
    obtain ⟨a,ac⟩ := (qr c).mp cq
    exact ⟨a,ff.input_mem_of_pairMember ac,ac⟩
  have cut {a c} (ac : Rd_entry_d a c F) := ((fr a c).mp ac).2.2
  have refl a (ab : M.mem a B) := (total a a ab ab).elim id id
  have incl {a b c d} (ac : Rd_entry_d a c F) (bd : Rd_entry_d b d F) :
      Rd_entry_d a b W ↔ M.MemberSubset c d := by
    have ab := ff.input_mem_of_pairMember ac
    have bb := ff.input_mem_of_pairMember bd
    constructor
    · intro le u uc
      obtain ⟨ub,ua⟩ := (cut ac u).mp uc
      exact (cut bd u).mpr ⟨ub,trans u a b ub ab bb ua le⟩
    · exact fun inc => ((cut bd a).mp (inc a ((cut ac a).mpr ⟨ab,refl a ab⟩))).2
  obtainₛ L,lr,ld := ⟪c,d ∈ Q | c ⊆ d ∧ ¬ d ⊆ c⟫ using J
  have comp c d (cq : M.mem c Q) (dq : M.mem d Q) : M.MemberSubset c d ∨ M.MemberSubset d c := by
    obtain ⟨a,ab,ac⟩ := rep c cq
    obtain ⟨b,bb,bd⟩ := rep d dq
    exact (total a b ab bb).imp (incl ac bd).mp (incl bd ac).mp
  have weak {c d} (cq : M.mem c Q) (dq : M.mem d Q) (cd : M.MemberSubset c d) :
      M.SameMembers c d ∨ Rd_entry_d c d L := by
    by_cases dc : M.MemberSubset d c
    · exact .inl (fun u => ⟨cd u,dc u⟩)
    · exact .inr ((ld c d).mpr ⟨cq,dq,cd,dc⟩)
  have order : M.IsSetCodedWellOrder J L Q := by
    refine ⟨⟨lr.1,⟨?_,?_⟩,?_⟩,?_⟩
    · exact fun c _ cc => ((ld c c).mp cc).2.2.2 (fun _ => id)
    · intro c cq d _ p pq cd dp
      obtain ⟨_,_,sub₁,no₁⟩ := (ld _ _).mp cd
      obtain ⟨_,_,sub₂,_⟩ := (ld _ _).mp dp
      exact (ld _ _).mpr ⟨cq,pq,(fun x xc => sub₂ x (sub₁ x xc)),fun pc => no₁ (fun x xd => pc x (sub₂ x xd))⟩
    · intro c cq d dq
      rcases comp c d cq dq with cd|dc
      · exact (weak cq dq cd).imp id Or.inl
      · rcases weak dq cq dc with same|lt
        · exact .inl (fun x => (same x).symm)
        · exact .inr (.inr lt)
    · rintro S sq ⟨c,cs⟩
      obtainₛ T,tr := ⟪a ∈ B | ∃ c ∈ S, rd_entry0_sat_l(a,c,F)⟫
      obtain ⟨a,ab,ac⟩ := rep c (sq c cs)
      obtain ⟨b,bt,low⟩ := least T (fun d dt => ((tr d).mp dt).1) ⟨a,(tr a).mpr ⟨ab,c,cs,ac⟩⟩
      obtain ⟨_,d,ds,bd⟩ := (tr b).mp bt
      refine ⟨d,ds,?_⟩
      intro p ps
      obtain ⟨x,xb,xp⟩ := rep p (sq p ps)
      exact weak (sq d ds) (sq p ps) ((incl bd xp).mp (low x ((tr x).mpr ⟨xb,p,ps,xp⟩)))
  obtain ⟨ζ,typ,_⟩ := ZF.wellOrderType_existsUnique Z J order
  have ord := typ.isOrdinal Z J order
  obtain ⟨j,jc,jr⟩ := typ
  have jf : M.IsSetFunctionFromTo J j Q ζ := by
    refine ⟨jc.1,jc.2.1,?_⟩
    intro c cq
    obtain ⟨i,ci⟩ := (jc.2.1 c).mp cq
    exact ⟨i,(jr i).mpr ⟨c,ci⟩,ci⟩
  have fq : M.IsSetFunctionFromTo J F B Q := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro a ab
    obtain ⟨c,_,ac⟩ := ff.2.2 a ab
    exact ⟨c,(qr c).mpr ⟨a,ac⟩,ac⟩
  obtainₛ Y,yf,yr := ⟪j ∘ F⟫ via fq,jf
  refine ⟨ζ,Y,ord,fn0_of_function_l K yf,?_,?_⟩
  · intro i ii
    obtain ⟨c,ci⟩ := (jr i).mp ii
    obtain ⟨a,ab,ac⟩ := rep c (jf.input_mem_of_pairMember ci)
    exact ⟨a,(yr a i).mpr ⟨ab,c,ac,ci⟩⟩
  · intro a b i k ai bk
    obtain ⟨_,c,ac,ci⟩ := (yr a i).mp ai
    obtain ⟨_,d,bd,dk⟩ := (yr b k).mp bk
    have cq := jf.input_mem_of_pairMember ci
    have dq := jf.input_mem_of_pairMember dk
    refine (incl ac bd).trans ⟨?_,?_⟩
    · intro cd
      rcases weak cq dq cd with eq|lt
      · obtain rfl := Z.1.eq_of_same_members c d eq
        exact (jf.1.2 _ _ _ ci dk) ▸ (fun _ => id)
      · have ik := (jc.relation_iff_mem Z J order ci dk).mp lt
        exact fun u ui => (ord.mem (jf.output_mem_of_pairMember dk)).transitive i ik u ui
    · intro ik
      apply Classical.byContradiction
      intro cd
      have dc := (comp c d cq dq).resolve_left cd
      have ki := (jc.relation_iff_mem Z J order dk ci).mp ((ld d c).mpr ⟨dq,cq,dc,cd⟩)
      exact KP.mem_irrefl_d K k (ik k ki)

set_predicate GhMSNormRank / ghMSNormRank_m (w R I n σ e V E O B ζ Y) in M using Z,J,Z.1 :=
  ⟪Formula.satisfies_isOrdinal_iff(ζ) ∧ Fn0_d(B,ζ,Y) ∧ (∀ i ∈ ζ, ∃ a, rd_entry0_sat_l(a,i,Y)) ∧
    ∀ a b i j, rd_entry0_sat_l(a,i,Y) → rd_entry0_sat_l(b,j,Y) →
      (GhMSNormLE(w,R,I,n,σ,e,a,b,V,E,O) ↔ i ⊆ j)⟫

theorem gh_martin_moschovakis_rank {w R I E O n σ e A κ V B : M.Domain}
    (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (num : M.IsSetFunctionFromTo J e I w) (clock : GhExactClock Z w E O)
    (ad : AD_d J) (cc : Rcc_d J w R) (dc : DcOnRealSubsets Z w R) (nw : M.mem n w)
    (sf : Fn0_d w w σ) (norm : Fn0_d A κ V) (ok : M.IsOrdinal κ)
    (codes : ∀ α, M.mem α B → Fn0_d w w α ∧ GhMSGood (M:=M) w R e A α) :
    ∃ ζ Y, GhMSNormRank Z w R I n σ e V E O B ζ Y := by
  obtain ⟨W,_,wr⟩ := gh_martin_norm_relation Z w R I n σ e V E O B
  obtain ⟨ζ,Y,ord,fn,surj,law⟩ := ms_collapse Z (B:=B) (W:=W) (by
    intro a b ab bb
    exact (gh_martin_norm_total Z real fs num clock nw sf norm codes ad ok ab bb).imp
      (fun h => (wr a b).mpr ⟨ab,bb,h⟩) (fun h => (wr b a).mpr ⟨bb,ab,h⟩)) (by
    intro a b c ab bb cb h k
    exact (wr a c).mpr ⟨ab,cb,gh_martin_norm_trans Z real fs num clock nw sf norm codes ab bb cb
      ((wr _ _).mp h).2.2 ((wr _ _).mp k).2.2⟩) (by
    intro S sub ne
    obtain ⟨a,aS,low⟩ := gh_martin_comparison_minimum Z real fs num clock ad cc dc nw sf norm ok
      (fun x xS => codes x (sub x xS)) ne
    exact ⟨a,aS,fun b bS => (wr a b).mpr ⟨sub a aS,sub b bS,low b bS⟩⟩)
  exact ⟨ζ,Y,ord,fn,surj,fun a b i j ai bj =>
    ⟨fun h => (law a b i j ai bj).mp ((wr a b).mpr ⟨(fn.bound_l ai).1,(fn.bound_l bj).1,h⟩),
      fun h => ((wr a b).mp ((law a b i j ai bj).mpr h)).2.2⟩⟩

#print axioms gh_martin_moschovakis_rank
end UltimateL.Intro.RankMarker
