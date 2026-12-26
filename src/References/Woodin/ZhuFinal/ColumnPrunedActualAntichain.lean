import ColumnPrunedMenuCells
import ColumnZhuCutoffUp
import ColumnZhuOuterCodeCutoff
import UBBooleanOrdinalSource
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
open UltimateL.RouteOrdGame
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 6000000

include Z W in
theorem pruned_disjoint_codes_down (e:FullMap N M)
    (allOrd:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {w R θ δ:N.Domain} (hw:N.IsOmega w) (th:Theta I R θ) (dt:N.mem δ θ)
    (card:N.IsLimitCardinal I δ) (wd:N.mem w δ) (upper:Baire_d J (e.map w) (e.map R)) (ad:AD_d J)
    {F P:M.Domain} (φ:Formula 1 2) (cl:φ.FreeClosed)
    (family:LowDisjointCodeFamily Z φ (e.map R) (e.map δ) F P):
    ∃G Q,LowDisjointCodeFamily W φ R δ G Q∧e.map G=F:=by
  have inf:N.IsInfiniteCardinal I w δ:=⟨card.1,ZF.exists_inclusionInjection W I (card.1.1.transitive.memberSubset wd)⟩
  have od:M.IsOrdinal (e.map δ):=(KP.kp_ord_image_l k K e.map e.inj e.full).mp card.1.1
  have rows i S (is:Rd_entry_d i S F):M.MemberSubset S (e.map δ):=by
    obtain ⟨mu,md,sm⟩:=family.small i S is
    exact fun a sa=>od.transitive mu md a (sm a sa)
  obtain ⟨G,Q,gf,ge,_⟩:=ordinal_code_family_down Z W e hw th dt inf upper ad family.fn rows
  have entry i S:Rd_entry_d i S G↔Rd_entry_d (e.map i) (e.map S) F:=
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).trans (ge ▸ Iff.rfl)
  have pay S x:LowCellPay φ S x↔LowCellPay φ (e.map S) (e.map x):=
    (vpPay_image Z W e allOrd φ cl _).trans (Formula.closed_env_l _ (vpPay_closed φ cl)
      (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  refine ⟨G,Q,⟨gf,?_,?_,?_⟩,ge⟩
  · intro i S is
    obtain ⟨mu,md,sm⟩:=family.small _ _ ((entry i S).mp is)
    obtain ⟨nu,nd,rfl⟩:=(e.full δ mu).mp md
    exact ⟨nu,nd,(image_subset_iff_l e.map e.inj e.full).mp sm⟩
  · intro i S is
    obtain ⟨x,xr,xs⟩:=family.nonempty _ _ ((entry i S).mp is)
    obtain ⟨y,yr,rfl⟩:=(e.full R x).mp xr
    exact ⟨y,yr,(pay S y).mpr xs⟩
  · intro i j S T x is jt xr sx tx
    exact e.inj (family.disjoint _ _ _ _ _ ((entry i S).mp is) ((entry j T).mp jt) (e.mem.mpr xr)
      ((pay S x).mp sx) ((pay T x).mp tx))

include Z W in
/-- Actual original-N low-code antichain source from one original
non-SCS set with an ordinal Suslin tree in the same-real outer AD
model. This supplies the full delta-indexed code family INSIDE the
original model, not a family merely existing in the outer model. -/
theorem pruned_actual_low_antichain (e:FullMap N M) (inner:Im_d e.map)
    {w R θ z f g B:N.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (card:N.IsCardinal I θ) (wθ:N.mem w θ)
    (det:∀η,N.mem η θ→OrdinalPullbackDetAt W w η R)
    (ze:∀u,¬N.mem u z) (zw:N.mem z w) (idx:Kc_index_d I w f g)
    (upper:Baire_d J (e.map w) (e.map R)) (ad':AD_d J)
    (br:N.MemberSubset B R) (bad:¬GhTwoSuslin W w R B)
    {Λ Y F T:M.Domain} (oΛ:M.IsOrdinal Λ) (pair:M.IsCartesianProduct J Y (e.map w) Λ)
    (fs:Fseq_space_d J (e.map w) Y F) (tree:Tree_d F T)
    (read:∀x,M.mem x (e.map R)→(Tp_projection_d J (e.map w) (e.map w) Y F T x↔M.mem x (e.map B))):
    ∃δ,N.mem δ θ∧N.IsLimitCardinal I δ∧N.mem w δ∧
      (∀η,N.IsOrdinal η→(∃u,N.mem u η)→(GhPresentedNorm W w R θ η↔N.mem η δ))∧
      (∀η Q,N.mem η δ→N.MemberSubset Q η→∃P,(∀a,N.mem a P→N.IsOrdinal a)∧
        ∀x,N.mem x R→¬RelativeIncl (M:=N) R P Q x)∧
      ∃φ:Formula 1 2,φ.FreeClosed∧∃G Q,LowDisjointCodeFamily W φ R δ G Q:=by
  obtain ⟨δ,dt,lim,wd,spec,noc,nonmax⟩:=vp_non_scs_outer_tree_cutoff Z W e inner real ad dc th card wθ det ze zw idx upper ad' br bad
    oΛ pair fs tree read
  obtain ⟨lim',noc'⟩:=vp_bounded_cutoff_up Z W e real.1 th dt lim wd upper ad' noc
  have allOrd:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a:=by
    intro a oa
    obtain ⟨b,rfl⟩:=inner.ord a oa
    exact ⟨b,(KP.kp_ord_image_l k K e.map e.inj e.full).mpr oa,rfl⟩
  have noSmall:=pruned_no_small_up Z W e allOrd real ad dc th det ze dt wd lim.1.1 br bad upper ad' nonmax
  obtain ⟨κ,U,E,C,L,p,oκ,uκ,pu,wf,labs,root⟩:=ordinal_suslin_finite_boolean_diagram Z upper oΛ pair fs tree
  obtain ⟨Q,words⟩:=ZF.fseq_space_exists_l J Z upper.1 (e.map w)
  have lm b t (bt:Rd_entry_d b t L):M.mem t Q:=by
    obtain ⟨n,nw,sf⟩:=labs b t bt
    exact (words t).mpr ⟨n,nw,fn0_function_l K sf⟩
  have root' x (xr:M.mem x (e.map R)) V (sv:Bsem_d J U E C L x V):M.mem p V↔M.mem x (e.map B):=
    (root x xr V sv).trans (read x xr)
  obtain ⟨I0,X,H,P,menu⟩:=pruned_hod_menu Z upper.1 lim' (e.mem.mpr wd) noc' oκ uκ pu wf words lm root' noSmall
  obtain ⟨φ,cl,G,Q',fam⟩:=pruned_menu_disjoint_codes Z upper lim' (e.mem.mpr wd) menu
  obtain ⟨G0,Q0,old,_⟩:=pruned_disjoint_codes_down Z W e allOrd real.1 th dt lim wd upper ad' φ cl fam
  exact ⟨δ,dt,lim,wd,spec,nonmax,φ,cl,G0,Q0,old⟩
#print axioms pruned_disjoint_codes_down
#print axioms pruned_actual_low_antichain
end UltimateL.RouteCol
