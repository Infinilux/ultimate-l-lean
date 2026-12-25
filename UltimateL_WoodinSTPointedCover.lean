import UltimateL_WoodinSTPointedRead
import UltimateL_WoodinSTTraceUnionProduct
import UltimateL_WoodinGHCountableMeet

/-! Positive ranges for genuine product representatives. The input
is a single system of countable local ordinal enumerations, not a
choice of representatives for the quotient, and it need not be
constant on a degree. Countable completeness first selects one
index on a cone. Determinacy then yields one real code for a range
meeting each sufficiently large degree and correct at all its points. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ S D μ κ z W V H γ q P C i f : M.Domain}

set_predicate GhSTValue / ghSTValue_m (P i x a) in M :=
  ⟪∃ p, kpair0_sat_l(p,i,x) ∧ rd_entry0_sat_l(p,a,P)⟫

structure GhSTLocalRows (w S R V P : M.Domain) : Prop where
  total : ∀ i, M.mem i R → ∀ x, M.mem x R → ∃ a, GhSTValue (M:=M) P i x a
  unique : ∀ i x a b, GhSTValue (M:=M) P i x a → GhSTValue (M:=M) P i x b → a=b
  bound : ∀ i x d Y a, M.mem i R → M.mem x R → GhSDegree S R x d →
    Rd_entry_d d Y V → GhSTValue (M:=M) P i x a → M.mem a Y
  cover : ∃ F, Fn0_d w R F ∧ ∀ x d Y a, M.mem x R → GhSDegree S R x d →
    Rd_entry_d d Y V → M.mem a Y → ∃ n i, Rd_entry_d n i F ∧ GhSTValue (M:=M) P i x a

include Z in
theorem gh_st_cofinal_read (degrees : GhSDegrees S R D)
    (mu : GhSCone (M:=M) R D μ) (ultra : FilterZF.Maximal_d (ℳ:=M) D μ)
    (cc : FilterZF.Cc_d w D μ) (rows : GhSTLocalRows (M:=M) w S R V P)
    (large : GhVarAddressLarge (M:=M) μ V f) :
    ∃ i A, M.mem i R ∧ M.MemberSubset A R ∧
      (∀ c, M.mem c R → ∃ x, M.mem x A ∧ GhSIn S x c) ∧
      ∀ x, M.mem x A → ∀ d, GhSDegree S R x d →
        ∃ a, GhSTValue (M:=M) P i x a ∧ Rd_entry_d d a f := by
  obtain ⟨F,ff,cover⟩ := rows.cover
  obtain ⟨B,bu,good⟩ := large
  obtainₛ L,l := ⟪D ∪ w⟫
  obtainₛ G,_rel,g := ⟪d,n ∈ L | ∃ i, rd_entry0_sat_l(n,i,F) ∧ ∃ x ∈ R,
    GhSDegree(S,R,x,d) ∧ ∃ a, GhSTValue(P,i,x,a) ∧ rd_entry0_sat_l(d,a,f)⟫ using J
  have hit d (db : M.mem d B) : ∃ n, M.mem n w ∧ Rd_entry_d d n G := by
    have dd := ultra.1.1 B bu d db
    obtain ⟨x,xr,dx⟩ := (degrees d).mp dd
    obtain ⟨Y,a,dY,da,ay⟩ := good d db
    obtain ⟨n,i,ni,val⟩ := cover x d Y a xr dx dY ay
    have nw := (ff.bound_l ni).1
    exact ⟨n,nw,(g d n).mpr ⟨(l d).mpr (.inl dd),(l n).mpr (.inr nw),i,ni,x,xr,dx,a,val,da⟩⟩
  obtain ⟨n,nw,L',lu,stab⟩ := gh_stable_digit Z ultra cc bu hit
  obtain ⟨i,ir,ni⟩ := ff.2.1 n nw
  obtainₛ A,read := ⟪x ∈ R | ∃ d, GhSDegree(S,R,x,d) ∧ ∃ a,
    GhSTValue(P,i,x,a) ∧ rd_entry0_sat_l(d,a,f)⟫ using J
  refine ⟨i,A,ir,fun x xa => ((read x).mp xa).1,?_,?_⟩
  · intro c cr
    obtain ⟨T,tu,t⟩ := gh_s_cone_basic Z mu cr
    obtain ⟨N,nu,nl,nt⟩ := ultra.1.2.2.2 L' T lu tu
    obtain ⟨d,dn⟩ := ultra.2.1 N nu
    obtain ⟨_,_,i',ni',x,xr,dx,ok⟩ := (g d n).mp (stab d (nl d dn))
    obtain rfl := (fn0_function_l K ff).1.2 n i i' ni ni'
    exact ⟨x,(read x).mpr ⟨xr,d,dx,ok⟩,((dx c).mp ((t d).mp (nt _ dn)).2).2⟩
  intro x xa d dx
  obtain ⟨_,d',dx',ok⟩ := (read x).mp xa
  have eq := Z.1.eq_of_same_members d' d fun t => (dx' t).trans (dx t).symm
  exact eq ▸ ok

def GhSTHits (R S μ P C f c i : M.Domain) : Prop :=
  (∃ B, M.mem B μ ∧ ∀ d, M.mem d B →
    ∃ x, M.mem x R ∧ GhSDegree S R x d ∧ Rd_entry_d c x C) ∧
  ∀ d x, M.mem x R → GhSDegree S R x d → Rd_entry_d c x C →
    ∃ a, GhSTValue (M:=M) P i x a ∧ Rd_entry_d d a f

set_option maxHeartbeats 2500000 in
theorem gh_st_pointed_cover (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D μ)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D μ) (cc : FilterZF.Cc_d w D μ)
    (prod : GhLarsonOmegaTwoProduct Z w S R D μ κ z W V H γ q)
    (rows : GhSTLocalRows (M:=M) w S R V P) :
    ∃ C, GhBinaryTest Z w R θ (fun c x => Rd_entry_d c x C) ∧
      ∀ f, M.mem f H → ∃ c i, M.mem c R ∧ M.mem i R ∧ GhSTHits (M:=M) R S μ P C f c i := by
  obtain ⟨T,E,V',L,_,num,lf,ranges⟩ := gh_s_pointed_ranges Z real ad S
  obtainₛ C,_rel,law := ⟪c,x ∈ R | GhSTPointed(w,R,T,E,V',L,c,x)⟫ using J
  refine ⟨C,?_,?_⟩
  · intro a b na nb
    apply gh_pc_congr Z (gh_st_pointed_test Z real ad dc th num lf V' na nb)
    intro x xf
    exact ((law _ _).trans ((and_iff_right ((real.2 _).mpr (fn0_function_l K (na.2.2 _ xf)))).trans
      (and_iff_right ((real.2 _).mpr (fn0_function_l K (nb.2.2 _ xf)))))).symm
  intro f fh
  obtain ⟨i,A,ir,sub,cof,ok⟩ :=
    gh_st_cofinal_read Z degrees mu ultra cc rows ((prod.family f).mp fh).2
  obtain ⟨c,cr,all,meets⟩ := ranges A sub cof
  obtain ⟨B,bu,base⟩ := gh_s_cone_basic Z mu cr
  refine ⟨c,i,cr,ir,⟨B,bu,?_⟩,?_⟩
  · intro d db
    obtain ⟨dd,cd⟩ := (base d).mp db
    obtain ⟨y,yr,dy⟩ := (degrees d).mp dd
    obtain ⟨r,x,rr,play,rx,xr,xy,yx⟩ := meets y yr ((dy c).mp cd).2
    obtain ⟨d',dx⟩ := gh_s_degree_exists Z S R x
    obtain rfl := (gh_s_degree_same_iff Z xr yr dx dy).mpr ⟨xy,yx⟩
    exact ⟨x,xr,dx,(law _ _).mpr ⟨cr,xr,r,rr,play,rx⟩⟩
  intro d x _ dx cx
  obtain ⟨_,_,r,rr,play,rx⟩ := (law c x).mp cx
  exact ok x (all _ rr play x rx) d dx

#print axioms gh_st_cofinal_read
#print axioms gh_st_pointed_cover
end UltimateL.Intro.RankMarker
