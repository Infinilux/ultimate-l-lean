import UBStrongCodeLocalEdge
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
set_option maxHeartbeats 2200000

set_predicate VpConfigRank / vpConfigRank_m (U G F Q w π H σ d p b) in M :=
  ⟪∃ a T E u,rd_entry0_sat_l(d,a,F) ∧ VpLocalSpace(U,G,d,a,Q,T) ∧
    VpLocalEdges(H,σ,T,a,E) ∧ VpChart(w,p,π,d,u) ∧ VpLeastDeadRank(T,a,E,u,b)⟫

set_predicate VpConfigBlock / vpConfigBlock_m (U G F Q w π H σ d p i) in M :=
  ⟪∃ a T E u b,rd_entry0_sat_l(d,a,F) ∧ VpLocalSpace(U,G,d,a,Q,T) ∧
    VpLocalEdges(H,σ,T,a,E) ∧ VpChart(w,p,π,d,u) ∧ VpLeastDeadRank(T,a,E,u,b) ∧ i ∈ a ∧
    (∀ v ∈ T,VpHere(E,u,i,v) → ∃ c ∈ b,VpLeastDeadRank(T,a,E,v,c))⟫

include Z in
theorem vp_local_space_unique {U G d a Q T T' : M.Domain}
    (h : VpLocalSpace U G d a Q T) (h' : VpLocalSpace U G d a Q T') : T=T' :=
  Z.1.eq_of_same_members T T' fun u=>(h u).trans (h' u).symm

include Z in
theorem vp_local_edges_unique {H σ T a E E' : M.Domain}
    (h : VpLocalEdges H σ T a E) (h' : VpLocalEdges H σ T a E') : E=E' :=
  Z.1.eq_of_same_members E E' fun t=>(h t).trans (h' t).symm

include Z in
theorem vp_chart_unique {w p π U G d a Q u u' : M.Domain}
    (h : VpChart w p π d u) (h' : VpChart w p π d u')
    (iso : VpPartialIso U G d a Q u) (iso' : VpPartialIso U G d a Q u') : u=u' := by
  apply Z.1.eq_of_same_members
  intro t
  constructor
  · intro tu
    obtain ⟨i,ia,q,qq,ti⟩ := iso.1 t tu
    obtain ⟨v,vi,vu⟩ := (h' i q).mpr ((h i q).mp ⟨t,ti,tu⟩)
    exact kpair_unique_l M Z.1 vi ti ▸ vu
  · intro tu
    obtain ⟨i,ia,q,qq,ti⟩ := iso'.1 t tu
    obtain ⟨v,vi,vu⟩ := (h i q).mpr ((h' i q).mp ⟨t,ti,tu⟩)
    exact kpair_unique_l M Z.1 vi ti ▸ vu

theorem vp_config_rank_unique {w D B U G F Q π H σ d p b c : M.Domain}
    (ff : M.IsSetFunctionFromTo J F D B)
    (h : VpConfigRank U G F Q w π H σ d p b)
    (h' : VpConfigRank U G F Q w π H σ d p c) : b=c := by
  obtain ⟨a,T,E,u,da,tl,el,chart,r⟩ := h
  obtain ⟨a',T',E',u',da',tl',el',chart',r'⟩ := h'
  have eq := ff.1.2 d a' a da' da
  subst a'
  have eq := vp_local_space_unique Z tl' tl
  subst T'
  have eq := vp_local_edges_unique Z el' el
  subst E'
  have eq := vp_chart_unique Z chart' chart ((tl u').mp (vp_dead_rank_ord r'.1).1)
    ((tl u).mp (vp_dead_rank_ord r.1).1)
  subst u'
  exact vp_least_dead_unique Z r r'

include Z in
theorem vp_min_rank_has_block {U G F Q w π H σ d p a T E u b : M.Domain}
    (da : Rd_entry_d d a F) (tl : VpLocalSpace U G d a Q T)
    (el : VpLocalEdges H σ T a E) (chart : VpChart w p π d u)
    (dead : VpDeadRank T a E u b) :
    ∃ i,M.mem i a ∧ VpConfigBlock U G F Q w π H σ d p i := by
  obtain ⟨Y,γ,r,cert,killed,read⟩ := vp_dead_min_table Z T a E
  have uy := (killed u).mpr ⟨b,dead⟩
  obtain ⟨c,_,uc⟩ := cert.2.2.1.2.1 u uy
  obtain ⟨i,ia,h⟩ := cert.2.2.2 u uy c uc
  exact ⟨i,ia,a,T,E,u,c,da,tl,el,chart,(read u c).mp uc,ia,
    fun v vt e=>(h v vt e).imp fun b' hb'=>⟨hb'.2,(read v b').mp hb'.1⟩⟩

/-- In the same local factor a blocking label and the actual next
chart give a genuinely smaller least rank. -/
theorem vp_block_chart_descend {w D B U G F Q π H σ d p p' a u v i : M.Domain}
    (ff : M.IsSetFunctionFromTo J F D B) (da : Rd_entry_d d a F)
    (chart : VpChart w p π d u) (chart' : VpChart w p' π d v)
    (iso : VpPartialIso U G d a Q u) (iso' : VpPartialIso U G d a Q v)
    (edge : VpEdge H σ u i v)
    (block : VpConfigBlock U G F Q w π H σ d p i) :
    ∃ b c,VpConfigRank U G F Q w π H σ d p b ∧
      VpConfigRank U G F Q w π H σ d p' c ∧ M.mem c b := by
  obtain ⟨a',T,E,u',b,da',tl,el,chart'',r,ia,low⟩ := block
  have eq := ff.1.2 d a' a da' da
  subst a'
  have eq := vp_chart_unique Z chart'' chart ((tl u').mp (vp_dead_rank_ord r.1).1) iso
  subst u'
  have vu := (tl v).mpr iso'
  obtain ⟨c,cb,rc⟩ := low v vu ((vp_local_edges_read Z el).mpr ⟨(tl u).mpr iso,ia,vu,edge⟩)
  exact ⟨b,c,⟨a,T,E,u,da,tl,el,chart,r⟩,⟨a,T,E,v,da,tl,el,chart',rc⟩,cb⟩

#print axioms vp_config_rank_unique
#print axioms vp_min_rank_has_block
#print axioms vp_block_chart_descend
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
