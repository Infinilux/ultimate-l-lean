import UBPointedOverwrite
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1800000

/-- Arbitrarily high constructibility degrees remain available after
fixing a real at one half of the input coordinates and one literal
finite input prefix. -/
theorem vp_pointed_input_above {w R S L H z x n b : M.Domain}
    (real : Baire_d J w R) (clock : Turns Z w L H)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (zr : M.mem z R) (xr : M.mem x R) (br : M.mem b R)
    (fixed : Re_d J L x z) (nw : M.mem n w) :
    ∃ a,M.mem a R ∧ Re_d J L a z ∧ RelLe (M:=M) S b a ∧
      ∀ i,M.mem i n → ∀ q,Rd_entry_d i q a ↔ Rd_entry_d i q x := by
  have xf := (real.2 x).mp xr
  have zf := (real.2 z).mp zr
  have bf := (real.2 b).mp br
  obtain ⟨t,tf,tz,tb⟩ := clock.join zf bf
  obtain ⟨p,pf,pc,_⟩ := ds_prefix_l J Z real.1 xf nw
  obtain ⟨a,af,ar⟩ := vp_overwrite_prefix Z real.1 nw pf tf
  have aa := (real.2 a).mpr af
  have same i (in' : M.mem i n) q : Rd_entry_d i q a ↔ Rd_entry_d i q x := by
    have iw := (real.1.isOrdinal K).transitive n nw i in'
    exact (ar i q).trans ⟨fun ⟨_,h⟩=>h.elim (fun h=>((pc.2 i q).mp h.2).2) (fun h=>(h.1 in').elim),
      fun h=>⟨iw,.inl ⟨in',(pc.2 i q).mpr ⟨in',h⟩⟩⟩⟩
  have aze : Re_d J L a z := by
    refine restrict_by (Z:=Z) clock.left.1 af zf ?_
    intro i n' q in' iq
    have tx := (fixed.2 i q).mp iq
    obtain ⟨j,ij,jq⟩ := tx
    obtain rfl := clock.left.1.1.2 i n' j in' ij
    by_cases nn : M.mem n' n
    · exact (same n' nn q).mpr jq
    · obtain ⟨j,ij,jq⟩ := (tz.2 i q).mp iq
      obtain rfl := clock.left.1.1.2 i n' j in' ij
      exact (ar n' q).mpr ⟨clock.left.1.output_mem_of_pairMember in',.inr ⟨nn,jq⟩⟩
  obtain ⟨u,uf,au⟩ := re_exists_l J Z clock.right.1 af
  have ur := (real.2 u).mpr uf
  have tail i (iw : M.mem i w) (ni : ¬ M.mem i n) q :
      Rd_entry_d i q b ↔ Rd_entry_d i q u := by
    obtain ⟨j,jw,ij⟩ := clock.right.1.2.2 i iw
    have jn : ¬ M.mem j n := fun jn=>ni ((real.1.members_areOrdinals K n nw).transitive j jn i (clock.lowH i j ij))
    have first (f r : M.Domain) (rel : Re_d J H r f) :
        Rd_entry_d i q f ↔ Rd_entry_d j q r := (rel.2 i q).trans
      ⟨fun ⟨k,ik,kq⟩=>clock.right.1.1.2 i j k ij ik ▸ kq,fun jq=>⟨j,ij,jq⟩⟩
    exact (first b t tb).trans ((ar j q).trans ⟨fun ⟨_,u⟩=>u.elim
      (fun h=>(jn h.1).elim) And.right,fun jq=>⟨jw,.inr ⟨jn,jq⟩⟩⟩).symm |>.trans (first u a au).symm
  have bu := vp_tail_rel_le Z (S:=S) real br ur nw tail
  have ua := clock_reindex_relative Z af clock uniform true au
  exact ⟨a,aa,aze,rel_le_trans Z bu ua,same⟩

#print axioms vp_pointed_input_above
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
