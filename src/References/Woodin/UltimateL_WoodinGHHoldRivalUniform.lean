import UltimateL_WoodinGHHoldRivalRecurrence
import UltimateL_WoodinGHCofinalStateCover

/-! One HC challenge bounds disagreement for every lower instruction and
every old assignment at once. The echo map, its range, and its image
assignments can change with the response. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {H w C Y q y U D Sy W P Sx m F r : M.Domain}

def GhHoldRivalUniform (H w C Y q y U D Sy W P Sx m F r A : M.Domain) : Prop :=
  ∀ l, M.mem l r → ∀ b, M.mem b D → ∀ z, M.mem z P →
    GhHoldRivalOffer Z H w C Y q y A b z →
    (Ssat_d J U Sy D F m l b ↔ Ssat_d J W Sx P F m l z)

private theorem offer_down {A a b z : M.Domain} (aA : M.mem a A)
    (h : GhHoldRivalOffer Z H w C Y q y A b z) :
    GhHoldRivalOffer Z H w C Y q y a b z := by
  obtain ⟨N,nh,f,fh,tn,yn,an,rest⟩ := h
  exact ⟨N,nh,f,fh,tn,yn,tn A an a aA,rest⟩

set_option maxHeartbeats 5800000 in
theorem gh_hold_rival_uniform (hw : M.IsOmega w) (dc : Dc_d J w)
    (space : ∀ a, M.mem a H ↔ Kh_counted_d w a)
    (rs : M.CardinalLessOrEqual J r w) (ds : M.CardinalLessOrEqual J D w)
    (low : ∀ l b, M.mem l r → ¬GhHoldRivalBad Z H w C Y q y U D Sy W P Sx m F l b) :
    ∃ A, M.mem A H ∧ GhHoldRivalUniform Z H w C Y q y U D Sy W P Sx m F r A := by
  classical
  apply Classical.byContradiction
  intro no
  have someBad a (ah : M.mem a H) : ∃ l b z, M.mem l r ∧ M.mem b D ∧ M.mem z P ∧
      GhHoldRivalOffer Z H w C Y q y a b z ∧ ¬(Ssat_d J U Sy D F m l b ↔
        Ssat_d J W Sx P F m l z) := by
    apply Classical.byContradiction
    intro none
    exact no ⟨a,ah,fun l lr b bd z zp off => Classical.byContradiction
      (fun diff => none ⟨l,b,z,lr,bd,zp,off,diff⟩)⟩
  obtainₛ B,prod := ⟪r × D⟫ using J
  have bs := ZF.countable_product_l J Z hw rs ds prod
  obtainₛ X,cup := ⟪B ∪ H⟫
  obtainₛ L,_rel,edge := ⟪p,A ∈ X | p ∈ B ∧ A ∈ H ∧ Formula.satisfies_isTransitive_iff(A) ∧
    ∃ l b, kpair0_sat_l(p,l,b) ∧ ∃ z ∈ P, GhHoldRivalOffer(H,w,C,Y,q,y,A,b,z) ∧
    ¬(Ssat_d(U,Sy,D,F,m,l,b) ↔ Ssat_d(W,Sx,P,F,m,l,z))⟫ using J
  obtain ⟨p,pB,cof⟩ := gh_cofinal_hc_label Z hw dc space bs
    (L:=L) (fun p A h => ((edge p A).mp h).2.2.2.2.1) (by
      intro a ah
      obtain ⟨A,ta,sa,aA,_⟩ := gh_hull_support Z hw ((space a).mp ah) ((space a).mp ah)
      have aH := (space A).mpr (gh_counted_subset Z hw ta sa (fun _ => id))
      obtain ⟨l,b,z,lr,bd,zp,off,diff⟩ := someBad A aH
      obtain ⟨p,pr⟩ := J.total l b
      have pB := (prod p).mpr ⟨l,lr,b,bd,pr⟩
      exact ⟨p,A,pB,(edge p A).mpr ⟨(cup p).mpr (.inl pB),(cup A).mpr (.inr aH),
        pB,aH,ta,l,b,pr,z,zp,off,diff⟩,aA⟩)
  obtain ⟨l,lr,b,bd,pr⟩ := (prod p).mp pB
  have diff a (ah : M.mem a H) : ∃ z, M.mem z P ∧ GhHoldRivalOffer Z H w C Y q y a b z ∧
      ¬(Ssat_d J U Sy D F m l b ↔ Ssat_d J W Sx P F m l z) := by
    obtain ⟨A,pA,aA⟩ := cof a ah
    obtain ⟨_,_,_,_,_,l',b',pr',z,zp,off,d⟩ := (edge p A).mp pA
    obtain ⟨rfl,rfl⟩ := J.injective pr pr'
    exact ⟨z,zp,offer_down Z aA off,d⟩
  apply low l b lr
  refine ⟨bd,?_⟩
  by_cases loc : Ssat_d J U Sy D F m l b
  · refine .inl ⟨loc,fun a ah => ?_⟩
    obtain ⟨z,zp,off,d⟩ := diff a ah
    exact ⟨z,zp,off,fun t => d (iff_of_true loc t)⟩
  refine .inr ⟨loc,fun a ah => ?_⟩
  obtain ⟨z,zp,off,d⟩ := diff a ah
  exact ⟨z,zp,off,Classical.byContradiction fun t => d (iff_of_false loc t)⟩

#print axioms gh_hold_rival_uniform
variable {A N h b z i j d T x α B E cy Hy cx Hx : M.Domain}

private theorem range_excludes (hw : M.IsOmega w) (hc : ∀ t, M.mem t H ↔ Kh_counted_d w t)
    (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (yh : Kh_counted_d w Y)
    (tc : M.TransitiveSet C) (cY : M.mem C Y) (wC : M.mem w C)
    (tab : GhHoldTable Z Y w U D m F cy Sy Hy) (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (rival : GhCutFrame Z Y w q y α U D)
    (cut : GhHoldRivalUniform Z H w C Y q y U D Sy W P Sx m F r A)
    (rm : M.mem r m) (bd : M.mem b D) (rd : Rd_entry_d r d F)
    (op : Sop_d J 3 d i j) (iw : M.mem i w) (jr : M.mem j r)
    (miss : ¬Ssat_d J U Sy D F m r b)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
    (step : GhEchoArrow Z true w y C Y q A N q h) (bz : Rd_entry_d b z h) :
    ∀ v z', Senv_update_d J z i v z' → Ssat_d J W Sx P F m j z' →
      ∀ t, M.mem t U → ¬Rd_entry_d t v h := by
  obtain ⟨wy,uy,ds,pr,_,ev⟩ := gh_hold_contents Z tab
  obtain ⟨_,_,_,_,_,ev'⟩ := gh_hold_contents Z top
  have jm := pr.2.1.1.transitive r rm j jr
  have e := step
  obtain ⟨tn,yn,an,oq,_,elem,hq,hy,hw',hC,fix⟩ := e
  have map : GhHullMap Z w N C Y h := ⟨ty,gh_thin_small Z hw yh,ty C cY,fix,elem⟩
  have source := (gh_cut_frames Z ty ry hw wy).mpr ⟨α,U,D,rival⟩
  let φ : Formula 1 2 := .conj ghMoveRud decode
  have cl : φ.FreeClosed := ⟨gh_move_rud_closed,decode_closed⟩
  have yes := (gh_move_with_rud Z decode ty).mpr ⟨ry,source⟩
  have rn := ((gh_move_with_rud Z decode tn).mp (gh_echo_image Z hw _ cl true yh ty cY step yes)).1
  have stable := gh_move_stable Z ty ry wy uy ds
  have fn := (gh_echo_elem_inj Z elem).1
  intro v z' upd pos t tu tv
  obtain ⟨b',up,_⟩ := senv_update_exists_l J Z (stable b bd).1 iw tu
  have b'd := (stable b bd).2 i iw t tu b' up
  obtain ⟨a,_,ba⟩ := fn.2.2 b' (ty D ds.1 b' b'd)
  have pu := (gh_hold_update Z hw map ry tn rn bz (fix i (tc w wC i iw)) tv ba).mp up
  obtain rfl := senv_update_unique_l J Z.1 pu upd
  have off : GhHoldRivalOffer Z H w C Y q y A b' a :=
    ⟨N,(hc N).mpr nh,h,(hc h).mpr hh,tn,yn,an,oq,elem,hq,hy,hw',hC,fix,ba⟩
  have old := (cut j jr b' b'd a (gh_hold_sat_mem Z pr ev' jm pos) off).mpr pos
  exact miss ((ssat_exists_l J Z pr ev rd op bd).mpr ⟨t,b',tu,up,old⟩)

def GhHoldRivalEscapes (H w C Y q y W P Sx m F r b i j A : M.Domain) : Prop :=
  ∀ a, M.mem a H → ∃ N h z, Kh_counted_d w N ∧ Kh_counted_d w h ∧ M.mem a N ∧
    GhEchoArrow Z true w y C Y q A N q h ∧ Rd_entry_d b z h ∧ M.mem z P ∧
    Ssat_d J W Sx P F m r z ∧ ∃ v z', M.mem v W ∧ Senv_update_d J z i v z' ∧
    Ssat_d J W Sx P F m j z'

def GhHoldRivalOutside (w C Y q y U W P Sx m F b i j A : M.Domain) : Prop :=
  ∀ N h z, Kh_counted_d w N → Kh_counted_d w h → GhEchoArrow Z true w y C Y q A N q h →
    Rd_entry_d b z h → ∀ v z', Senv_update_d J z i v z' → Ssat_d J W Sx P F m j z' →
      ∀ t, M.mem t U → ¬Rd_entry_d t v h

variable {R θ I f g₀ V L : M.Domain} (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (gap : GhIndexedGap Z w R θ I x f g₀) (wide : GhThinWide Z w R x)

include gap wide cl in
set_option maxHeartbeats 6000000 in
theorem gh_hold_rival_uniform_competition
    (oq : M.IsOrdinal q) (qh : Kh_counted_d w q) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (ch : Kh_counted_d w C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (base : GhCutFrame Z C w q x α V E) (small : M.CardinalLessOrEqual J L w) :
    ∃ H y Y U D W P m F k g cy Sy Hy cx Sx Hx r b d i j A,
      (∀ a, M.mem a H ↔ Kh_counted_d w a) ∧ M.mem y R ∧ ¬M.mem y L ∧ ¬Od_d y ∧
      Kh_counted_d w Y ∧ M.TransitiveSet Y ∧ Rd_closed_d Y ∧ M.mem C Y ∧
      GhCutFrame Z Y w q y α U D ∧ GhMovePoint (M:=M) φ Y q y ∧
      GhCutFrame Z T w q x α W P ∧ GhExitTape Z w q x α V m F k g ∧
      GhHoldTable Z Y w U D m F cy Sy Hy ∧ GhHoldTable Z T w W P m F cx Sx Hx ∧
      M.mem r m ∧ M.mem b D ∧ Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧
      M.mem i w ∧ M.mem j r ∧ ¬Ssat_d J U Sy D F m r b ∧ M.mem A H ∧
      GhHoldRivalUniform Z H w C Y q y U D Sy W P Sx m F r A ∧
      GhHoldRivalEscapes Z H w C Y q y W P Sx m F r b i j A ∧
      GhHoldRivalOutside Z w C Y q y U W P Sx m F b i j A := by
  obtain ⟨H,y,Y,U,D,W,P,m,F,k,g,cy,Sy,Hy,cx,Sx,Hx,r,b,d,i,j,hc,yr,out,non,yh,
    ty,ry,cY,rival,pass,global,tape,tab,top,rm,bd,rd,op,iw,jr,miss,yes,low⟩ :=
    gh_hold_rival_competition Z φ cl gap wide oq qh tt rt inside root test ch tc rc base L small
  have hw := gap.real.1
  obtain ⟨_,_,ds,pr,_,_⟩ := gh_hold_contents Z tab
  obtain ⟨_,_,_,_,_,ev'⟩ := gh_hold_contents Z top
  have rh := gh_hc_trans m (gh_hc_trans Y yh m tab.2.2.2.2.2.1) r rm
  obtain ⟨A,ah,cut⟩ := gh_hold_rival_uniform Z hw gap.dc hc
    (gh_thin_small Z hw rh) (gh_thin_small Z hw (gh_hc_trans Y yh D ds.1)) low
  refine ⟨H,y,Y,U,D,W,P,m,F,k,g,cy,Sy,Hy,cx,Sx,Hx,r,b,d,i,j,A,hc,yr,out,non,yh,
    ty,ry,cY,rival,pass,global,tape,tab,top,rm,bd,rd,op,iw,jr,miss,ah,cut,?_,?_⟩
  · intro a aH
    obtain ⟨B,tB,sB,AB,aB⟩ := gh_hull_support Z hw ((hc A).mp ah) ((hc a).mp aH)
    obtain ⟨z,zp,⟨N,nH,h,hH,tn,yn,BN,orq,el,hq,hy,hw',hC,fix,bz⟩,sat⟩ :=
      yes B ((hc B).mpr (gh_counted_subset Z hw tB sB fun _ => id))
    exact ⟨N,h,z,(hc N).mp nH,(hc h).mp hH,tn B BN a aB,
      ⟨tn,yn,tn B BN A AB,orq,rfl,el,hq,hy,hw',hC,fix⟩,bz,zp,sat,
      (ssat_exists_l J Z pr ev' rd op zp).mp sat⟩
  intro N h z nh hh step bz
  exact range_excludes Z hw hc ty ry yh tc cY (gh_hold_domain Z base).1 tab top rival cut
    rm bd rd op iw jr miss nh hh step bz

#print axioms gh_hold_rival_uniform_competition

end UltimateL.Intro.RankMarker
