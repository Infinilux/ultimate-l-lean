import UltimateL_WoodinGHBoundedFinite
import UltimateL_WoodinGHBoundedPullback

/-! On a successor cut the only new information needed is a two-way
test for the last rank versus all lower ranks. Both tests may answer
arbitrarily off the cut. No uniformity of rank fibers is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded

theorem gh_cut_digit_preimage {w R f D : M.Domain}
    (real : Baire_d J w R) (ff : Fn0_d w w f) (tree : GhPositiveTree Z w D) :
    ∃ B, GhPositiveTree Z w B ∧
      ∀ c u, Fn0_d w w c → Cp0_d w w w c f u → (M.mem c B ↔ M.mem u D) := by
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  obtainₛ (point) h,hf,rd := ⟪c ∈ R ↦ u ∈ R | Cp0_d(w,w,w,c,f,u)⟫ using J
  case value =>
    intro c cr
    obtain ⟨u,cu⟩ := cp0_exists_l K (rf c cr) ff
    exact ⟨u,(real.2 u).mpr (fn0_function_l K cu.1),cu,fun v cv =>
      cp0_unique_l Z.1 (rf c cr) ff cu cv⟩
  have map : Map (M:=M) w R h := by
    refine ⟨fn0_of_function_l K hf,?_⟩
    intro c cr u _ cu i iw
    obtain ⟨n,sc,nw⟩ := real.1.1.2 i iw
    refine ⟨n,nw,?_⟩
    intro c' cr' u' _ cu' agree a ia
    obtain ⟨b,_,ib⟩ := (rf c cr).2.1 i iw
    have ib' := agree i sc.predecessor_mem b ib
    exact (((rd c' u').mp cu').2.value_l (rf c' cr') ff ib').mpr
      ((((rd c u).mp cu).2.value_l (rf c cr) ff ib).mp ia)
  obtainₛ B,law := ⟪c ∈ R | ∃ u ∈ R, rd_entry0_sat_l(c,u,h) ∧ u ∈ D⟫
  have ok c u (cf : Fn0_d w w c) (cu : Cp0_d w w w c f u) : M.mem c B ↔ M.mem u D := by
    have cr := (real.2 c).mpr (fn0_function_l K cf)
    have ur := (real.2 u).mpr (fn0_function_l K cu.1)
    have tu := (rd c u).mpr ⟨cr,cu⟩
    constructor
    · intro cb
      obtain ⟨_,v,_,tv,vd⟩ := (law c).mp cb
      exact hf.1.2 c v u tv tu ▸ vd
    exact fun ud => (law c).mpr ⟨cr,u,ur,tu,ud⟩
  have red : Reduces (M:=M) w R B D :=
    ⟨h,map,fun c cr u _ cu => ok c u (rf c cr) ((rd c u).mp cu).2⟩
  exact ⟨B,gh_positive_tree_of_reduction Z real red tree,ok⟩

private theorem cut_digits {w f g u v c : M.Domain}
    (uf : Fn0_d w w u) (vf : Fn0_d w w v)
    (code : GhCodePair w f g u v c) :
    Cp0_d w w w c f u ∧ Cp0_d w w w c g v := by
  constructor
  · refine ⟨uf,?_⟩
    intro i iw
    obtain ⟨a,aw,ia⟩ := uf.2.1 i iw
    obtain ⟨b,bw,ib⟩ := vf.2.1 i iw
    obtain ⟨z,zw,iz⟩ := code.1.2.1 i iw
    exact ⟨z,zw,a,aw,iz,(code.2 i iw a aw b bw z zw ia ib iz).1,ia⟩
  · refine ⟨vf,?_⟩
    intro i iw
    obtain ⟨a,aw,ia⟩ := uf.2.1 i iw
    obtain ⟨b,bw,ib⟩ := vf.2.1 i iw
    obtain ⟨z,zw,iz⟩ := code.1.2.1 i iw
    exact ⟨z,zw,b,bw,iz,(code.2 i iw a aw b bw z zw ia ib iz).2,ib⟩

/- Each sign is an independent positive tree, not a complement required
globally. The ambient model, the coding pair and both rank entries stay fixed. -/
set_option maxHeartbeats 1600000 in
theorem gh_pair_cut_successor {w R f g F T α β L H : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (oa : M.IsOrdinal α) (sc : M.SuccessorOf α β)
    (compare : ∀ u v c p q, M.mem u R → M.mem v R → GhCodePair w f g u v c →
       Rd_entry_d u p F → Rd_entry_d v q F → (M.mem c T ↔ M.mem p q))
    (prev : GhPairCutTree Z w R f g F T β)
    (lo : GhPositiveTree Z w L) (hi : GhPositiveTree Z w H)
    (low : ∀ u p, M.mem u R → Rd_entry_d u p F → M.mem p α → (M.mem u L ↔ M.mem p β))
    (high : ∀ v q, M.mem v R → Rd_entry_d v q F → M.mem q α → (M.mem v H ↔ ¬ M.mem q β)) :
    GhPairCutTree Z w R f g F T α := by
  obtain ⟨κ,Q,G,U,ok,pQ,gs,ut,solve⟩ := prev
  obtainₛ B,law := ⟪x ∈ R | tp_projection_sat_l(w,w,Q,G,U,x)⟫ using J
  have old : GhPositiveTree Z w B := ⟨κ,ok,Q,G,U,pQ,gs,ut,
    fun x xf => ((law x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))).symm⟩
  obtain ⟨A,ap,readA⟩ := gh_cut_digit_preimage Z real idx.fst lo
  obtain ⟨C,cp,readC⟩ := gh_cut_digit_preimage Z real idx.snd hi
  obtainₛ D,un := ⟪C ∪ B⟫
  have dp := gh_positive_tree_join Z real.1 cp old (fun x _ => un x)
  obtainₛ E,inter := ⟪x ∈ A | x ∈ D⟫
  obtain ⟨η,oy,P,I,S,pP,fs,st,test⟩ := gh_positive_tree_meet Z real.1 idx ap dp (fun x _ => inter x)
  refine ⟨η,P,I,S,oy,pP,fs,st,?_⟩
  intro u v c p q ur vr code up vq pa qa
  obtain ⟨cu,cv⟩ := cut_digits (fn0_of_function_l K ((real.2 u).mp ur))
    (fn0_of_function_l K ((real.2 v).mp vr)) code
  have cr := (real.2 c).mpr (fn0_function_l K code.1)
  rw [test c code.1,inter c,un c,readA c u code.1 cu,readC c v code.1 cv,
    low u p ur up pa,high v q vr vq qa,law c,and_iff_right cr]
  have cmp := compare u v c p q ur vr code up vq
  rcases (sc q).mp qa with qb|eq
  · constructor
    · rintro ⟨pb,neg | hit⟩
      · exact (neg qb).elim
      · exact (solve u v c p q ur vr code up vq pb qb).mp hit
    intro ct
    have pb := (oa.mem sc.predecessor_mem).transitive q qb p (cmp.mp ct)
    exact ⟨pb,.inr ((solve u v c p q ur vr code up vq pb qb).mpr ct)⟩
  · have eq' := Z.1.eq_of_same_members q β eq
    subst q
    exact ⟨fun yes => cmp.mpr yes.1,fun ct => ⟨cmp.mp ct,.inl (KP.mem_irrefl_d K β)⟩⟩

#print axioms gh_cut_digit_preimage
#print axioms gh_pair_cut_successor
end UltimateL.Intro.RankMarker
