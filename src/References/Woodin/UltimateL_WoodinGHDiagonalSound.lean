import UltimateL_WoodinGHDiagonalLimit

/-! Decode the main branch and the witnesses for all its prefixes
from a single diagonal branch. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative
variable {t q r k v s u m l i o : M.Domain}
variable (hw : M.IsOmega w) (idx : Kc_index_d J w f g)
    (pair : M.IsCartesianProduct J Q w η) (prod : M.IsCartesianProduct J A w Q)
    (fs : Fseq_space_d J w Q F) (hs : Fseq_space_d J w A H)
    (read : ∀ t, M.mem t S ↔ M.mem t H ∧ GhDiagonalWord Z w Q L f g o t)
    (qf : M.IsSetFunctionFromTo J q w A) (qb : Branch_d (M := M) H S q)

def GhDiagonalPath (w Q F L x : M.Domain) : Prop :=
  ∃ b, M.IsSetFunctionFromTo J b w Q ∧ M.IsLeftFunctionProjection J x b w w ∧
    ∀ s, M.mem s F → M.MemberSubset s b →
      ∃ T, Rd_entry_d s T L ∧ Tp_projection_d J w w Q F T x

include hw idx pair prod qf in
theorem gh_synced_row (sync : GhTapeSync (M := M) f g q)
    (left : M.IsLeftFunctionProjection J x q w w) (rw : M.mem r w) :
    ∃ b, M.IsSetFunctionFromTo J b w Q ∧ M.IsLeftFunctionProjection J x b w w ∧
      ∀ n s, M.IsSetFunctionFromTo J s n Q → M.MemberSubset s b →
        GhRowPrefix Z Q f g q r n s := by
  obtain ⟨b,bf,row⟩ := gh_chart_matrix_decode_row Z hw idx prod qf rw
  refine ⟨b,bf,⟨left.1,?_⟩,?_⟩
  · intro k a
    constructor
    · intro ka
      obtain ⟨v,vq,kv⟩ := bf.2.2 k (left.1.input_mem_of_pairMember ka)
      obtain ⟨c,_,i,_,vc⟩ := (pair v).mp vq
      obtain rfl := sync r k v c i a ((row k v).mp kv).2 vc ((left.2 k a).mp ka)
      exact ⟨v,i,kv,vc⟩
    rintro ⟨v,i,kv,va⟩
    obtain ⟨c,_,kc⟩ := left.1.2.2 k (bf.input_mem_of_pairMember kv)
    obtain rfl := sync r k v a i c ((row k v).mp kv).2 va ((left.2 k c).mp kc)
    exact kc
  intro n s sf sub
  refine ⟨sf,?_⟩
  rintro i v ⟨p,pair,ps⟩
  exact ((row i v).mp ⟨p,pair,sub p ps⟩).2

include hw idx pair prod fs hs read in
set_option maxHeartbeats 1500000 in
theorem gh_diagonal_sound (ow : M.mem o w) (fn : M.IsSetFunction J L)
    (hit : Tp_projection_d J w w A H S x) : GhDiagonalPath Z w Q F L x := by
  obtain ⟨q,qf,qb,left⟩ := hit
  have good := gh_diagonal_word_limit Z hw idx hs read qf qb ow
  obtain ⟨b,bf,bx,first⟩ := gh_synced_row Z hw idx pair prod qf good.1 left ow
  refine ⟨b,bf,bx,?_⟩
  intro s sf sb
  obtain ⟨n,nw,sn⟩ := (fs s).mp sf
  obtain ⟨r,succ,rw⟩ := hw.1.2 n nw
  obtain ⟨u,uf,ux,later⟩ := gh_synced_row Z hw idx pair prod qf good.1 left rw
  have check := good.2 n nw r rw succ s (first n s sn sb)
  obtain ⟨t,tf,cut,_⟩ := ds_prefix_l J Z hw uf ow
  obtain ⟨T,st,_⟩ := check o ow t (later _ t tf ((ds_restrict_iff_l J tf uf.1).mp cut))
  refine ⟨T,st,u,uf,?_,ux⟩
  intro v vf vu
  obtain ⟨m,mw,vm⟩ := (fs v).mp vf
  obtain ⟨T',st',vt⟩ := check m mw v (later m v vm vu)
  exact fn.2 s T' T st' st ▸ vt

#print axioms gh_synced_row
#print axioms gh_diagonal_sound
end UltimateL.Intro.RankMarker
