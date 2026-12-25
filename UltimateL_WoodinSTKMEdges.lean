import UltimateL_WoodinSTWidthSupremum
import UltimateL_WoodinGHPathLimit
import UltimateL_WoodinGHSliceReads
import UltimateL_WoodinGHLegalStep
import UltimateL_WoodinGHBatchThread

/-! Kunen--Martin for the strict comparison convention. A branch
carries both real endpoints (interleaved in its first track) and
the ordinal witnesses (its second track). The endpoint maps are
actual set functions of the model; their agreeing-endpoint test
is closed under simultaneous prefix limits. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R Q B X Y f α H T p x y b c : M.Domain}

set_predicate GhKMMeet / ghKMMeet_m (X Y b c) in M :=
  ⟪∃ r, rd_entry0_sat_l(b,r,Y) ∧ rd_entry0_sat_l(c,r,X)⟫

/-- An internal space of directed edges, with source X and target Y.
No well-foundedness is imposed on finite approximations. -/
structure GhKMEdges (w R Q B X Y f α : M.Domain) : Prop where
  omega : M.IsOmega w
  rank : M.IsSetFunctionFromTo J f R α
  onto : M.IsSetSurjectiveOnto J f R α
  src : M.IsSetFunctionFromTo J X B R
  dst : M.IsSetFunctionFromTo J Y B R
  letters : ∀ b, M.mem b B → Fn0_d w Q b
  closed : ∀ b, Fn0_d w Q b →
    (∀ n, M.mem n w → ∃ u, M.mem u B ∧ GhNear (M:=M) n b u) → M.mem b B
  glue : ∀ b c, M.mem b B → M.mem c B →
    (∀ n, M.mem n w → ∃ u v, M.mem u B ∧ M.mem v B ∧
      GhNear (M:=M) n b u ∧ GhNear (M:=M) n c v ∧ GhKMMeet (M:=M) X Y u v) →
    GhKMMeet (M:=M) X Y b c
  lower : ∀ b x y i j, Rd_entry_d b x X → Rd_entry_d b y Y →
    Rd_entry_d x i f → Rd_entry_d y j f → M.mem j i
  realize : ∀ x y i j, Rd_entry_d x i f → Rd_entry_d y j f → M.mem j i →
    ∃ b, M.mem b B ∧ Rd_entry_d b x X ∧ Rd_entry_d b y Y

private theorem gh_km_endpoint (real : Baire_d J w R)
    (pair : M.IsCartesianProduct J Q w p) (bf : ∀ b, M.mem b B → Fn0_d w Q b)
    {u : M.Domain → M.Domain} (name : GhRealName (M:=M) w u) :
    ∃ X, M.IsSetFunctionFromTo J X B R ∧
      (∀ b, M.mem b B → ∀ t, M.IsLeftFunctionProjection J t b w w →
        Rd_entry_d b (u t) X) ∧
      ∀ b x, Rd_entry_d b x X → ∀ i, M.mem i w → ∃ n, M.mem n w ∧
        ∀ c y, Rd_entry_d c y X → GhNear (M:=M) n b c →
          ∀ a, Rd_entry_d i a x ↔ Rd_entry_d i a y := by
  obtain ⟨G,_,read⟩ := name.1
  obtainₛ (point) X,fn,law := ⟪b ∈ B ↦ x ∈ R | ∃ t,
    Formula.satisfies_isLeftFunctionProjection_iff(t,b,w,w) ∧ rd_entry0_sat_l(t,x,G)⟫ using J
  case value =>
    intro b hb
    obtain ⟨t,v,tf,vf,z⟩ := gh_unpack Z pair (bf b hb)
    have left := gh_path_left Z tf vf z
    refine ⟨u t,(real.2 _).mpr (fn0_function_l K (name.2.2 t tf)),
      ⟨t,left,(read t tf _).mpr rfl⟩,?_⟩
    rintro x ⟨a,la,ax⟩
    obtain rfl := gh_path_left_eq Z left la
    exact ((read t tf x).mp ax).symm
  have get b (hb : M.mem b B) t (left : M.IsLeftFunctionProjection J t b w w) :
      Rd_entry_d b (u t) X :=
    (law b _).mpr ⟨hb,t,left,(read t (fn0_of_function_l K left.1) _).mpr rfl⟩
  refine ⟨X,fn,get,?_⟩
  intro b x bx i iw
  have hb := fn.input_mem_of_pairMember bx
  obtain ⟨t,v,tf,vf,z⟩ := gh_unpack Z pair (bf b hb)
  obtain rfl := fn.1.2 b x _ bx (get b hb t (gh_path_left Z tf vf z))
  obtain ⟨n,nw,digit⟩ := gh_named_digit Z real name tf iw
  refine ⟨n,nw,?_⟩
  intro c y cy near
  have hc := fn.input_mem_of_pairMember cy
  obtain ⟨d,r,df,rf,e⟩ := gh_unpack Z pair (bf c hc)
  obtain rfl := fn.1.2 c y _ cy (get c hc d (gh_path_left Z df rf e))
  exact digit d df (gh_path_unpair Z tf vf z df rf e near).1

theorem gh_km_edges_on {U : M.Domain} (real : Baire_d J w R) (sub : M.MemberSubset U R)
    (rank : M.IsSetFunctionFromTo J f U α)
    (onto : M.IsSetSurjectiveOnto J f U α)
    (pair : M.IsCartesianProduct J Q w p) (space : Fseq_space_d J w Q H)
    (read : ∀ t, M.mem t R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w t y x →
      (Tp_projection_d J w w Q H T t ↔ GhRankLt (M:=M) α f y x)) :
    ∃ B X Y, GhKMEdges Z w U Q B X Y f α := by
  obtain ⟨D,ds⟩ := ZF.exists_functionSpace Z J w Q
  obtainₛ B,mem := ⟪b ∈ D | Branch_d(H,T,b)⟫
  have bf b (hb : M.mem b B) := fn0_of_function_l K ((ds b).mp ((mem b).mp hb).1)
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  obtain ⟨X,src,sx,cx⟩ := gh_km_endpoint Z real pair bf coord.2.1
  obtain ⟨Y,dst,sy,cy⟩ := gh_km_endpoint Z real pair bf coord.1
  -- Every genuine edge has both endpoints in the partial domain.
  -- We never complete the norm by assigning a rank off that domain.
  have sound b (hb : M.mem b B) x (bx : Rd_entry_d b x X) y (by' : Rd_entry_d b y Y) :
      GhRankLt (M:=M) α f y x := by
    obtain ⟨t,v,tf,vf,z⟩ := gh_unpack Z pair (bf b hb)
    have left := gh_path_left Z tf vf z
    obtain rfl := src.1.2 b x _ bx (sx b hb t left)
    obtain rfl := dst.1.2 b y _ by' (sy b hb t left)
    exact (read t ((real.2 t).mpr left.1) _
      (src.output_mem_of_pairMember bx) _ (dst.output_mem_of_pairMember by') (spl t tf)).mp
      ⟨b,(ds b).mp ((mem b).mp hb).1,((mem b).mp hb).2,left⟩
  have both b (hb : M.mem b B) : (∃ x, M.mem x U ∧ Rd_entry_d b x X) ∧
      (∃ y, M.mem y U ∧ Rd_entry_d b y Y) := by
    obtain ⟨x,_,bx⟩ := src.2.2 b hb
    obtain ⟨y,_,by'⟩ := dst.2.2 b hb
    obtain ⟨_,_,yj,_,_,xi,_⟩ := sound b hb x bx y by'
    exact ⟨⟨x,rank.input_mem_of_pairMember xi,bx⟩,y,rank.input_mem_of_pairMember yj,by'⟩
  refine ⟨B,X,Y,real.1,rank,onto,⟨src.1,src.2.1,fun b hb => (both b hb).1⟩,
    ⟨dst.1,dst.2.1,fun b hb => (both b hb).2⟩,bf,?_,?_,?_,?_⟩
  · intro b fn lim
    refine (mem b).mpr ⟨(ds b).mpr (fn0_function_l K fn),gh_path_branch_limit Z space ?_⟩
    intro n nw
    obtain ⟨u,hu,near⟩ := lim n nw
    exact ⟨u,near,((mem u).mp hu).2⟩
  · intro b c hb hc lim
    obtain ⟨x,xr,bx⟩ := dst.2.2 b hb
    obtain ⟨y,yr,cy'⟩ := src.2.2 c hc
    have eq : x=y := by
      apply (fn0_of_function_l K ((real.2 x).mp xr)).ext_l Z.1
        (fn0_of_function_l K ((real.2 y).mp yr))
      intro i iw
      obtain ⟨a,_,ia⟩ := ((real.2 x).mp xr).2.2 i iw
      obtain ⟨n,nw,d1⟩ := cy b x bx i iw
      obtain ⟨m,mw,d2⟩ := cx c y cy' i iw
      obtain ⟨k,kw,nk,mk⟩ := gh_later Z real.1 nw mw
      obtain ⟨u,v,_,_,bu,cv,t,ut,vt⟩ := lim k kw
      have ok := (real.1.isOrdinal K).mem kw
      exact ⟨a,ia,(d2 v t vt (gh_near_down (ok.transitive.memberSubset mk) cv) a).mpr
        ((d1 u t ut (gh_near_down (ok.transitive.memberSubset nk) bu) a).mp ia)⟩
    exact ⟨x,bx,eq.symm ▸ cy'⟩
  · intro b x y i j bx by' xi yj
    obtain ⟨j',_,yj',i',_,xi',lt⟩ := sound b (src.input_mem_of_pairMember bx) x bx y by'
    obtain rfl := rank.1.2 _ j j' yj yj'
    obtain rfl := rank.1.2 _ i i' xi xi'
    exact lt
  intro x y i j xi yj lt
  have xr := sub x (rank.input_mem_of_pairMember xi)
  have yr := sub y (rank.input_mem_of_pairMember yj)
  obtain ⟨t,tr,split⟩ := gh_split_pair Z real yr xr
  obtain ⟨b,fn,br,left⟩ := (read t tr x xr y yr split).mpr
    ⟨j,rank.output_mem_of_pairMember yj,yj,i,rank.output_mem_of_pairMember xi,xi,lt⟩
  have hb := (mem b).mpr ⟨(ds b).mpr fn,br⟩
  obtain ⟨eq,eq'⟩ := gh_split_eq Z real.1 (spl t (fn0_of_function_l K left.1)) split
  exact ⟨b,hb,eq' ▸ sx b hb t left,eq ▸ sy b hb t left⟩

theorem gh_km_edges (real : Baire_d J w R) (rank : M.IsSetFunctionFromTo J f R α)
    (onto : M.IsSetSurjectiveOnto J f R α)
    (pair : M.IsCartesianProduct J Q w p) (space : Fseq_space_d J w Q H)
    (read : ∀ t, M.mem t R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w t y x →
      (Tp_projection_d J w w Q H T t ↔ GhRankLt (M:=M) α f y x)) :
    ∃ B X Y, GhKMEdges Z w R Q B X Y f α := by
  exact gh_km_edges_on Z real (fun _ => id) rank onto pair space read

#print axioms gh_km_edges_on
#print axioms gh_km_edges
end UltimateL.Intro.RankMarker
