import UBDerivedLevyBlock
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (Z : W.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem vp_levy_block_top {ω D κ B L : W.Domain} (hw : W.IsOmega ω) (κD : W.mem κ D)
    (block : VpLevyBlock Z ω D κ B L) : ∃ b,W.mem b B∧∀ q,W.mem q B→Entry_d W q b L := by
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtain ⟨a,pa⟩ := J.total κ o
  obtain ⟨b,br⟩ := KP.exists_singleton K a
  have entry i s : Entry_d W i s b↔i=κ∧s=o := by
    constructor
    · rintro ⟨a',pair,ab⟩
      exact kpair_injective_l W ((br a').mp ab ▸ pair) pa
    · rintro ⟨rfl,rfl⟩; exact ⟨a,pa,(br a).mpr rfl⟩
  have finite := ZF.finite_insert_l J Z hw (ZF.finite_empty_l J Z hw oe) (fun x=>(br x).trans
    ⟨Or.inr,fun h=>h.elim (fun h=>(oe x h).elim) id⟩)
  have bB := (block.members b).mpr ⟨⟨fun a' ab=>⟨κ,o,(br a').mp ab ▸ pa⟩,
      fun i s t is it=>((entry i s).mp is).2.trans ((entry i t).mp it).2.symm⟩,
    finite,⟨o,(entry κ o).mpr ⟨rfl,rfl⟩⟩,fun i s is=>by
      obtain ⟨rfl,rfl⟩ := (entry i s).mp is
      exact ⟨κD,s,ow,ds_empty_fun_l J oe⟩⟩
  refine ⟨b,bB,fun q qB=>(block.order q b).mpr ⟨qB,bB,?_⟩⟩
  intro i s is
  obtain ⟨rfl,rfl⟩ := (entry i s).mp is
  obtain ⟨t,it⟩ := ((block.members q).mp qB).2.2.1
  exact ⟨t,it,fun x xo=>(oe x xo).elim⟩

include Z in
theorem vp_levy_block_replace {ω D κ B L p s t : W.Domain} (hw : W.IsOmega ω)
    (block : VpLevyBlock Z ω D κ B L) (pB : W.mem p B) (ks : Entry_d W κ s p)
    (st : W.MemberSubset s t) (ft : ∃ m,W.mem m ω∧W.IsSetFunctionFromTo J t m κ) :
    ∃ q,Below_d W B L B q p∧Entry_d W κ t q := by
  have fp := (block.members p).mp pB
  obtain ⟨v,vpair,vp⟩ := ks
  obtain ⟨Sv,sv⟩ := KP.exists_singleton K v
  obtain ⟨p',pr⟩ := KP.difference_exists_d K Sv p
  have read p₀ : W.mem p₀ p'↔W.mem p₀ p∧p₀≠v := (pr p₀).trans (and_congr_right fun _=>not_congr (sv p₀))
  obtain ⟨a,pair⟩ := J.total κ t
  obtain ⟨q,qr⟩ := KP.exists_insert K p' a
  have eq i x : Entry_d W i x q↔(i≠κ∧Entry_d W i x p)∨(i=κ∧x=t) := by
    constructor
    · rintro ⟨u,up,uq⟩
      rcases (qr u).mp uq with h|rfl
      · have orig := (read u).mp h
        refine .inl ⟨?_,u,up,orig.1⟩
        rintro rfl
        have xs := fp.1.2 i x s ⟨u,up,orig.1⟩ ⟨v,vpair,vp⟩
        subst x
        exact orig.2 (kpair_unique_l W Z.1 up vpair)
      · exact .inr (kpair_injective_l W up pair)
    · rintro (⟨ne,u,up,op⟩|⟨rfl,rfl⟩)
      · exact ⟨u,up,(qr u).mpr (.inl ((read u).mpr ⟨op,fun eq=>ne ((kpair_injective_l W (eq ▸ up) vpair).1)⟩))⟩
      · exact ⟨a,pair,(qr a).mpr (.inr rfl)⟩
  have pfin := ZF.finite_subset_l J Z fp.2.1 (fun x hx=>((read x).mp hx).1)
  have qfin := ZF.finite_insert_l J Z hw pfin qr
  have qfn : W.IsSetFunction J q := ⟨fun u uq=>by
      rcases (qr u).mp uq with h|rfl
      · exact fp.1.1 u ((read u).mp h).1
      · exact ⟨κ,t,pair⟩,
    fun i x y ix iy=>by
      rcases (eq i x).mp ix with ⟨ne,h⟩|⟨ie,xe⟩ <;> rcases (eq i y).mp iy with ⟨ne',h'⟩|⟨ie',ye⟩
      · exact fp.1.2 i x y h h'
      · exact (ne ie').elim
      · exact (ne' ie).elim
      · exact xe.trans ye.symm⟩
  have qB := (block.members q).mpr ⟨qfn,qfin,⟨t,(eq κ t).mpr (.inr ⟨rfl,rfl⟩)⟩,fun i x ix=>by
    rcases (eq i x).mp ix with ⟨ne,h⟩|⟨rfl,rfl⟩
    · exact fp.2.2.2 i x h
    · exact ⟨(fp.2.2.2 i s ⟨v,vpair,vp⟩).1,ft⟩⟩
  refine ⟨q,⟨qB,fun eq=>KP.mem_irrefl_d K B (eq ▸ qB),(block.order q p).mpr ⟨qB,pB,?_⟩⟩,(eq κ t).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro i x ix
  by_cases ne : i=κ
  · subst i
    have xs := fp.1.2 κ x s ix ⟨v,vpair,vp⟩
    exact ⟨t,(eq κ t).mpr (.inr ⟨rfl,rfl⟩),xs.symm ▸ st⟩
  · exact ⟨x,(eq i x).mpr (.inl ⟨ne,ix⟩),fun _ h=>h⟩

include Z in
theorem vp_levy_block_csurj {ω D κ B L : W.Domain} (hw : W.IsOmega ω)
    (inh : ∃ x,W.mem x κ) (block : VpLevyBlock Z ω D κ B L) : Csurj_d Z B L B κ ω κ := by
  obtain ⟨S,R,space,O,order⟩ := fseq_collapse_order_l Z hw κ
  have row p (pB : W.mem p B) s (ks : Entry_d W κ s p) : W.mem s S := (space s).mpr (((block.members p).mp pB).2.2.2 κ s ks).2
  refine ⟨fun p pB=>((block.members p).mp pB).1,fun p pB=>((block.members p).mp pB).2.2.1,
    fun p pB s ks=>by
      obtain ⟨m,hm,fs⟩ := (space s).mp (row p pB s ks)
      exact ⟨fs.1,fun a b ab=>⟨hw.transitive K m hm a (fs.input_mem_of_pairMember ab),fs.output_mem_of_pairMember ab⟩⟩,
    fun p q pq s t ps qt=>?_,?_,?_⟩
  · obtain ⟨u,ku,tu⟩ := ((block.order p q).mp pq).2.2 κ t qt
    exact (((block.members p).mp ((block.order p q).mp pq).1).1.2 κ u s ku ps) ▸ tu
  · intro i iw p pB pne
    obtain ⟨s,ks⟩ := ((block.members p).mp pB).2.2.1
    obtain ⟨t,tp,y,iy⟩ := fseq_input_extend_l Z hw space order inh iw (row p pB s ks)
    obtain ⟨q,qp,kt⟩ := vp_levy_block_replace Z hw block pB ks ((order t s).mp tp.2.2).2.2 ((space t).mp tp.1)
    exact ⟨q,qp,t,y,kt,iy⟩
  · intro y yκ p pB pne
    obtain ⟨s,ks⟩ := ((block.members p).mp pB).2.2.1
    obtain ⟨t,tp,i,iy⟩ := fseq_output_extend_l Z hw space order yκ (row p pB s ks)
    obtain ⟨q,qp,kt⟩ := vp_levy_block_replace Z hw block pB ks ((order t s).mp tp.2.2).2.2 ((space t).mp tp.1)
    exact ⟨q,qp,t,i,kt,iy⟩

#print axioms vp_levy_block_top
#print axioms vp_levy_block_csurj
end UltimateL.HODSeat.RelativeDegree.Vopenka
