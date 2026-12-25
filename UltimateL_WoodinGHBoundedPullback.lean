import UltimateL_WoodinGHBoundedCuts
import UltimateL_WoodinGHBoundedWadgeGame

/-! Positive trees are closed under the very maps returned by the partial
game. Each node records both an input and a finite piece of an old
branch. Existence of a locally compatible value of h is a node test,
not a global selector. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction

set_predicate GhLiftedWord / ghLiftedWord_m (R h F S q) in M :=
  ⟪(∃ x ∈ R, ∃ y ∈ R, rd_entry0_sat_l(x,y,h) ∧
      ∀ i p a v b l, rd_entry0_sat_l(i,p,q) → kpair0_sat_l(p,a,v) → kpair0_sat_l(v,b,l) →
        rd_entry0_sat_l(i,a,x) ∧ rd_entry0_sat_l(i,b,y)) ∧
    (∀ s ∈ F, (∀ i v, rd_entry0_sat_l(i,v,s) →
      ∃ p a, rd_entry0_sat_l(i,p,q) ∧ kpair0_sat_l(p,a,v)) → s ∈ S)⟫

private theorem push_entry {i p s t : M.Domain}
    (sub : M.MemberSubset s t) (ip : Rd_entry_d i p s) : Rd_entry_d i p t :=
  ip.elim fun u h => ⟨u,h.1,sub u h.2⟩

private theorem lift_word_mono {R h F S q r : M.Domain}
    (sub : M.MemberSubset r q) (good : GhLiftedWord R h F S q) :
    GhLiftedWord R h F S r := by
  obtain ⟨⟨x,xr,y,yr,xy,hx⟩,old⟩ := good
  refine ⟨⟨x,xr,y,yr,xy,fun i p a v b l ip => hx i p a v b l (push_entry sub ip)⟩,?_⟩
  intro s sf all
  apply old s sf
  intro i v iv
  obtain ⟨p,a,ip,pa⟩ := all i v iv
  exact ⟨p,a,push_entry sub ip,pa⟩

set_option maxHeartbeats 1600000 in
theorem gh_bounded_lift_projection {w R h κ Q A F G S : M.Domain}
    (real : Baire_d J w R) (map : Map (M:=M) w R h)
    (pQ : M.IsCartesianProduct J Q w κ) (prod : M.IsCartesianProduct J A w Q)
    (fs : Fseq_space_d J w Q F) (gs : Fseq_space_d J w A G) :
    ∃ U, Tree_d (M:=M) G U ∧ ∀ x y, M.mem x R → M.mem y R → Rd_entry_d x y h →
      (Tp_projection_d J w w A G U x ↔ Tp_projection_d J w w Q F S y) := by
  obtainₛ U,law := ⟪q ∈ G | GhLiftedWord(R,h,F,S,q)⟫
  refine ⟨U,⟨fun q qu => ((law q).mp qu).1,
    fun q qu r rg sub => (law r).mpr ⟨rg,lift_word_mono sub ((law q).mp qu).2⟩⟩,?_⟩
  intro x y xr yr xy
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  have yf := (real.2 y).mp yr
  rw [tp_zip_branch_l Z prod xf]
  constructor
  · rintro ⟨b,z,bf,zf,zip,br⟩
    have bz := fn0_function_l K zf
    have old : Branch_d (M:=M) F S b := by
      intro s sf sb
      obtain ⟨n,nw,sfn⟩ := (fs s).mp sf
      obtain ⟨q,qf,cut,_⟩ := ds_prefix_l J Z real.1 bz nw
      have sub := (ds_restrict_iff_l J qf bz.1).mp cut
      have good := ((law q).mp (br q ((gs q).mpr ⟨n,nw,qf⟩) sub)).2
      apply good.2 s sf
      intro i v iv
      have ib := push_entry sb iv
      obtain ⟨a,_,ia⟩ := xf.2.1 i (bf.bound_l ib).1
      obtain ⟨p,pa⟩ := J.total a v
      exact ⟨p,a,(cut.2 i p).mpr ⟨sfn.input_mem_of_pairMember iv,
        (zip i p).mpr ⟨a,v,ia,ib,pa⟩⟩,pa⟩
    have digit i v a l (iv : Rd_entry_d i v b) (av : KPair_d M v a l) :
        Rd_entry_d i a y := by
      have iw := (bf.bound_l iv).1
      obtain ⟨n,nw,agree⟩ := map.2 x xr y yr xy i iw
      obtain ⟨m,mw,im,sub⟩ : ∃ m, M.mem m w ∧ M.mem i m ∧ M.MemberSubset n m := by
        have ow := real.1.isOrdinal K
        rcases KP.ordinal_trichotomy_l K (ow.mem iw) (ow.mem nw) with rfl|lt|gt
        · obtain ⟨m,sc,mw⟩ := real.1.1.2 i iw
          exact ⟨m,mw,sc.predecessor_mem,fun j ji => (sc j).mpr (.inl ji)⟩
        · exact ⟨n,nw,lt,fun _ => id⟩
        · obtain ⟨m,sc,mw⟩ := real.1.1.2 i iw
          exact ⟨m,mw,sc.predecessor_mem,fun j jn =>
            (sc j).mpr (.inl ((ow.mem iw).transitive n gt j jn))⟩
      obtain ⟨q,qf,cut,_⟩ := ds_prefix_l J Z real.1 bz mw
      have qz := (ds_restrict_iff_l J qf bz.1).mp cut
      obtain ⟨x',xr',y',yr',xy',match'⟩ :=
        ((law q).mp (br q ((gs q).mpr ⟨m,mw,qf⟩) qz)).2.1
      have near : Initial (M:=M) n x x' := by
        intro j jn c jc
        obtain ⟨u,uq,ju⟩ := bf.2.1 j (xf.bound_l jc).1
        obtain ⟨d,_,t,_,dt⟩ := (pQ u).mp uq
        obtain ⟨p,cp⟩ := J.total c u
        exact (match' j p c u d t ((cut.2 j p).mpr ⟨sub j jn,
          (zip j p).mpr ⟨c,u,jc,ju,cp⟩⟩) cp dt).1
      obtain ⟨c,_,ic⟩ := xf.2.1 i iw
      obtain ⟨p,cp⟩ := J.total c v
      have ia := (match' i p c v a l ((cut.2 i p).mpr ⟨im,
        (zip i p).mpr ⟨c,v,ic,iv,cp⟩⟩) cp av).2
      obtain ⟨a',_,ia'⟩ := yf.2.2 i iw
      have aa := ((real.2 y').mp yr').1.2 i a' a (agree x' xr' y' yr' xy' near a' ia') ia
      exact aa ▸ ia'
    refine ⟨b,fn0_function_l K bf,old,yf,fun i a => ⟨?_,?_⟩⟩
    · intro ia
      obtain ⟨v,vq,iv⟩ := bf.2.1 i (yf.input_mem_of_pairMember ia)
      obtain ⟨a',_,l,_,av⟩ := (pQ v).mp vq
      obtain rfl := yf.1.2 i a a' ia (digit i v a' l iv av)
      exact ⟨v,l,iv,av⟩
    · rintro ⟨v,l,iv,av⟩
      exact digit i v a l iv av
  · rintro ⟨b,bf,br,left⟩
    obtain ⟨z,zf,zip⟩ := td_zip_exists_l Z prod xf (fn0_of_function_l K bf)
    refine ⟨b,z,fn0_of_function_l K bf,zf,zip,?_⟩
    intro q qg qz
    refine (law q).mpr ⟨qg,⟨x,xr,y,yr,xy,?_⟩,?_⟩
    · intro i p a v u l ip av ul
      obtain ⟨a',v',ia,iv,av'⟩ := (zip i p).mp (push_entry qz ip)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M av av'
      exact ⟨ia,(left.2 i u).mpr ⟨v,l,iv,ul⟩⟩
    intro s sf all
    apply br s sf
    intro e es
    obtain ⟨n,_,sfn⟩ := (fs s).mp sf
    obtain ⟨i,v,ev⟩ := sfn.1.1 e es
    obtain ⟨p,a,ip,av⟩ := all i v ⟨e,ev,es⟩
    obtain ⟨a',v',_,iv,av'⟩ := (zip i p).mp (push_entry qz ip)
    obtain rfl := (kpair_injective_l M av av').2
    obtain ⟨e',ev',eb⟩ := iv
    exact (J.unique ev ev').symm ▸ eb

theorem gh_positive_tree_of_reduction {w R E B : M.Domain}
    (real : Baire_d J w R) (red : Reduces (M:=M) w R E B)
    (tree : GhPositiveTree Z w B) : GhPositiveTree Z w E := by
  obtain ⟨h,map,read⟩ := red
  obtain ⟨κ,ord,Q,F,S,pQ,fs,_,law⟩ := tree
  obtain ⟨A,prod⟩ := ZF.exists_cartesianProduct Z J w Q
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z real.1 A
  obtain ⟨U,tr,proj⟩ := gh_bounded_lift_projection (S:=S) Z real map pQ prod fs gs
  obtainₛ X,un := ⟪w ∪ κ⟫
  obtain ⟨η,hart⟩ := ZF.exists_hartogsNumber Z J X
  have wy := (hart.2 w (real.1.isOrdinal K)).mpr
    (ZF.exists_inclusionInjection Z J (fun x xw => (un x).mpr (.inl xw)))
  have ky := (hart.2 κ ord).mpr
    (ZF.exists_inclusionInjection Z J (fun x xk => (un x).mpr (.inr xk)))
  have inf : M.IsInfiniteCardinal J w η :=
    ⟨hart.isCardinal Z J,ZF.exists_inclusionInjection Z J (hart.1.transitive w wy)⟩
  obtain ⟨e,inj⟩ := ZF.infinite_product_l J Z real.1 inf inf.2
    (ZF.exists_inclusionInjection Z J (hart.1.transitive κ ky)) pQ
  obtain ⟨P,pP⟩ := ZF.exists_cartesianProduct Z J w η
  obtain ⟨H,hs⟩ := ZF.fseq_space_exists_l J Z real.1 P
  obtain ⟨_,chart⟩ := exists_coord_inj Z prod pP inj
  obtain ⟨T,st,_,same⟩ := recode_tree_of_inj Z real.1 chart gs hs tr
  refine ⟨η,hart.1,P,H,T,pP,hs,st,?_⟩
  intro x xf
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  obtain ⟨y,yr,xy⟩ := map.1.2.1 x xr
  exact (same x).trans ((proj x y xr yr xy).trans
    ((law y (fn0_of_function_l K ((real.2 y).mp yr))).trans (read x xr y yr xy).symm))

#print axioms gh_bounded_lift_projection
#print axioms gh_positive_tree_of_reduction
end UltimateL.Intro.RankMarker
