import UltimateL_WoodinKWCountedRun

/-! A ground dense family can be met in the exterior even though only ZF is
available there. Both the poset and its specified dense family are countable
there. The recursion includes every *internal* natural index. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 510000
open LargeCardinal Pmax


set_predicate GhKWNext / ghKWNext_m (T e s t) in M using Z.1 :=
  ⟪∃ i p j q A, kpair0_sat_l(s,i,p) ∧ kpair0_sat_l(t,j,q) ∧
     Formula.satisfies_isSuccessor_iff(j,i) ∧ rd_entry0_sat_l(i,A,e) ∧
     q ∈ A ∧ rd_entry0_sat_l(q,p,T)⟫

theorem gh_kw_dense_run {P T w D e p₀ : M.Domain}
    (O : Cond_order_d M P T P) (hw : M.IsOmega w)
    (count : M.CardinalLessOrEqual J P w)
    (dense : ∀ A, M.mem A D → Dense_set_d M P T P A)
    (ef : M.IsSetFunctionFromTo J e w D)
    (onto : M.IsSetSurjectiveOnto J e w D) (hp₀ : M.mem p₀ P) :
    ∃ H, M.mem p₀ H ∧ Gset_d P T P D H := by
  obtainₛ S,prod := ⟪w × P⟫ using J
  obtainₛ R,_rel,edges := ⟪s, t ∈ S | GhKWNext(T,e,s,t)⟫ using J
  have small := ZF.countable_product_l J Z hw (ZF.exists_inclusionInjection Z J
    (show M.MemberSubset w w from fun _ h => h)) count prod
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨s₀,basis⟩ := J.total o p₀
  obtain ⟨f,ff,zero,chain⟩ := gh_kw_counted_run (R:=R) Z hw small
    ((prod s₀).mpr ⟨o,ow,p₀,hp₀,basis⟩) (by
      intro s hs
      obtain ⟨i,iw,p,pp,pair⟩ := (prod s).mp hs
      obtain ⟨j,suc,jw⟩ := hw.1.2 i iw
      obtain ⟨A,ad,iA⟩ := ef.2.2 i iw
      obtain ⟨q,qp,qA⟩ := (dense A ad).2 p pp (fun eq => KP.mem_irrefl_d K P (eq ▸ pp))
      obtain ⟨t,paired⟩ := J.total j q
      have ht := (prod t).mpr ⟨j,jw,q,qp.1,paired⟩
      exact ⟨t,ht,(edges s t).mpr ⟨hs,ht,i,p,j,q,A,pair,paired,suc,iA,qA,qp.2.2⟩⟩)
  have number : ∀ i, M.mem i w → ∀ s, M.PairMember J i s f → ∃ p, J.Codes s i p := by
    apply hw.induction
    · obtainₛ C,cut := ⟪i ∈ w | ∀ s, rd_entry0_sat_l(i,s,f) → ∃ p, kpair0_sat_l(s,i,p)⟫
      exact ⟨C,cut⟩
    · intro b eb s bs
      have bo := Z.1.eq_of_same_members b o (fun x => iff_of_false (eb x) (empty x))
      have ss := ff.1.2 b s s₀ bs (zero b eb)
      exact ⟨p₀,ss.symm ▸ bo.symm ▸ basis⟩
    · intro i iw ih j suc t jt
      obtain ⟨s,_,is⟩ := ff.2.2 i iw
      obtain ⟨p,sp⟩ := ih s is
      obtain ⟨_,_,i',p',j',q,A,sp',tq,suc',_⟩ := (edges s t).mp (chain i j s t suc is jt)
      have eq := (J.injective sp sp').1
      subst i'
      exact ⟨q,suc'.eq Z.1 suc ▸ tq⟩
  obtain ⟨_,g,_,gf,coords⟩ := ZF.function_coords_l J Z ff
    (fun s hs => ((prod s).mp hs).elim fun i h => h.2.elim fun p hp => ⟨i,p,h.1,hp.1,hp.2⟩)
  have point i p (ip : M.PairMember J i p g) : ∃ s, M.PairMember J i s f ∧ J.Codes s i p := by
    have hi := gf.input_mem_of_pairMember ip
    obtain ⟨s,_,is⟩ := ff.2.2 i hi
    obtain ⟨q,sq⟩ := number i hi s is
    exact ⟨s,is,gf.1.2 i q p (coords i s i q is sq).2 ip ▸ sq⟩
  have step i j p q (suc : M.SuccessorOf j i) (ip : M.PairMember J i p g)
      (jq : M.PairMember J j q g) :
      Entry_d M q p T ∧ ∀ A, M.PairMember J i A e → M.mem q A := by
    obtain ⟨s,is,sp⟩ := point i p ip
    obtain ⟨t,jt,tq⟩ := point j q jq
    obtain ⟨_,_,i',p',j',q',A',sp',tq',_,ia',qa,qp⟩ := (edges s t).mp (chain i j s t suc is jt)
    obtain ⟨eqi,eqp⟩ := J.injective sp' sp
    obtain ⟨eqj,eqq⟩ := J.injective tq' tq
    subst i' p' j' q'
    exact ⟨qp,fun A ia => ef.1.2 i A' A ia' ia ▸ qa⟩
  obtain ⟨H,members,filter,_⟩ := sequence_filter_l Z O hw gf
    (fun i j p q suc ip jq => (step i j p q suc ip jq).1) (by
      intro A hA
      obtain ⟨i,iw,iA⟩ := onto A hA
      obtain ⟨j,suc,jw⟩ := hw.1.2 i iw
      obtain ⟨p,_,ip⟩ := gf.2.2 i iw
      obtain ⟨q,_,jq⟩ := gf.2.2 j jw
      exact ⟨j,q,jq,(step i j p q suc ip jq).2 A iA⟩)
  have op := (coords o s₀ o p₀ (zero o empty) basis).2
  exact ⟨H,(members p₀).mpr ⟨hp₀,o,p₀,op,O.refl p₀ hp₀⟩,filter⟩

#print axioms gh_kw_dense_run
end UltimateL.Intro.RankMarker
