import UltimateL_WoodinGHPresentedNorm
import UltimateL_WoodinGHOrdinalNameFibers
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1600000
include Z in
/-- Clip an actual presented norm at a nonempty smaller ordinal.
All comparison tests use fixed real names already in its range;
there is no uniform choice of names for ordinal values. -/
theorem vp_presented_truncate {w R θ η μ:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (ord:M.IsOrdinal η) (small:M.mem μ η) (ne:∃ a,M.mem a μ)
    (norm:GhPresentedNorm Z w R θ η):GhPresentedNorm Z w R θ μ := by
  obtain ⟨F,Y,fn,onto,pres,law⟩:=norm
  obtain ⟨l,r,co,spl⟩:=gh_coordinates_split Z real
  have cmp:GhBinaryTest Z w R θ (GhRankLt (M:=M) η F):=by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,pres,fun x xf=>law x ((real.2 _).mpr (fn0_function_l K xf)) _
      ((real.2 _).mpr (fn0_function_l K (co.1.2.2 _ xf))) _
      ((real.2 _).mpr (fn0_function_l K (co.2.1.2.2 _ xf))) (spl x xf)⟩
  obtain ⟨d,dd⟩:=ne
  have dη:=ord.transitive _ small _ dd
  obtain ⟨a,ar,aμ⟩:=onto μ small
  obtain ⟨b,br,bd⟩:=onto d dη
  obtainₛ (point) H,hf,hr:=⟪x∈R ↦ i∈μ | (i∈μ∧rd_entry0_sat_l(x,i,F))∨(i=d∧∀j∈μ,¬rd_entry0_sat_l(x,j,F))⟫ using I
  case value =>
    intro x xr
    obtain ⟨i,iη,xi⟩:=fn.2.2 x xr
    by_cases im:M.mem i μ
    · exact ⟨i,im,.inl ⟨im,xi⟩,fun j h=>h.elim (fun h=>fn.1.2 _ _ _ xi h.2) (fun h=>(h.2 i im xi).elim)⟩
    · have no:∀j,M.mem j μ→¬Rd_entry_d x j F:=fun j jm xj=>im (fn.1.2 _ _ _ xi xj ▸ jm)
      exact ⟨d,dd,.inr ⟨rfl,no⟩,fun j h=>h.elim (fun h=>(no j h.1 h.2).elim) (fun h=>h.1.symm)⟩
  have ho:M.IsSetSurjectiveOnto I H R μ:=by
    intro i im
    obtain ⟨x,xr,xi⟩:=onto i (ord.transitive _ small _ im)
    exact ⟨x,xr,(hr x i).mpr ⟨xr,.inl ⟨im,xi⟩⟩⟩
  have rc x y i j (xi:Rd_entry_d x i F) (yj:Rd_entry_d y j F):
      GhRankLt (M:=M) η F x y↔M.mem i j:=by
    constructor
    · rintro ⟨i',_,xi',j',_,yj',ij⟩
      exact (fn.1.2 _ _ _ xi' xi) ▸ (fn.1.2 _ _ _ yj' yj) ▸ ij
    · intro ij
      exact ⟨i,fn.output_mem_of_pairMember xi,xi,j,fn.output_mem_of_pairMember yj,yj,ij⟩
  classical
  have hc x i k (xi:Rd_entry_d x i F) (xk:Rd_entry_d x k H):
      k=(if M.mem i μ then i else d):=by
    classical
    rcases ((hr x k).mp xk).2 with ⟨km,hit⟩|⟨kd,no⟩
    · have ki:=fn.1.2 _ _ _ hit xi
      have im: M.mem i μ:=ki ▸ hf.output_mem_of_pairMember xk
      simp [im,ki]
    · have no':¬M.mem i μ:=fun h=>no i h xi
      simp [no',kd]
  let P x y := ((GhRankLt (M:=M) η F x a ∧ GhRankLt (M:=M) η F y a) ∧ GhRankLt (M:=M) η F x y) ∨
    ((GhRankLt (M:=M) η F x a ∧ ¬GhRankLt (M:=M) η F y a) ∧ GhRankLt (M:=M) η F x b) ∨
    ((¬GhRankLt (M:=M) η F x a ∧ GhRankLt (M:=M) η F y a) ∧ GhRankLt (M:=M) η F b y)
  have pinR (c:M.Domain) (cr:M.mem c R):GhPointclass Z w R θ (fun x=>GhRankLt (M:=M) η F x c):=
    gh_pc_pin_real Z real ad dc th co cr _ (cmp co.1 co.2.1)
  have pinL (c:M.Domain) (cr:M.mem c R):GhPointclass Z w R θ (fun x=>GhRankLt (M:=M) η F c x):=
    gh_pc_pin_real Z real ad dc th co cr (fun x y=>GhRankLt (M:=M) η F y x) (cmp co.2.1 co.1)
  have L:=gh_pc_subst Z real ad dc th co.1 (pinR a ar)
  have Rr:=gh_pc_subst Z real ad dc th co.2.1 (pinR a ar)
  have X:=gh_pc_subst Z real ad dc th co.1 (pinR b br)
  have Yy:=gh_pc_subst Z real ad dc th co.2.1 (pinL b br)
  have np:=gh_pc_not Z real ad dc th L
  have nq:=gh_pc_not Z real ad dc th Rr
  have pc:GhPointclass Z w R θ (fun x=>P (l x) (r x)):=
    gh_pc_or Z real ad dc th (gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th L Rr) (cmp co.1 co.2.1))
      (gh_pc_or Z real ad dc th (gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th L nq) X)
        (gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th np Rr) Yy))
  obtain ⟨V,vp,read⟩:=pc
  refine ⟨H,V,hf,ho,vp,?_⟩
  intro t tr x xr y yr s
  have tf:=fn0_of_function_l K ((real.2 _).mp tr)
  obtain ⟨e1,e2⟩:=gh_split_eq Z real.1 (spl t tf) s
  obtain ⟨i,iη,xi⟩:=fn.2.2 x xr
  obtain ⟨j,jη,yj⟩:=fn.2.2 y yr
  obtain ⟨k,kμ,xk⟩:=hf.2.2 x xr
  obtain ⟨m,mμ,ym⟩:=hf.2.2 y yr
  have hc' : GhRankLt (M:=M) μ H x y↔M.mem k m:=by
    constructor
    · rintro ⟨k',_,xk',m',_,ym',km⟩
      exact (hf.1.2 _ _ _ xk' xk) ▸ (hf.1.2 _ _ _ ym' ym) ▸ km
    · intro km
      exact ⟨k,kμ,xk,m,mμ,ym,km⟩
  rw [hc']
  apply (read t tf).trans
  change P (l t) (r t) ↔ M.mem k m
  rw [e1,e2]
  unfold P
  rw [rc x a i μ xi aμ,rc y a j μ yj aμ,rc x y i j xi yj,rc x b i d xi bd,rc b y d j bd yj,hc x i k xi xk,hc y j m yj ym]
  by_cases im:M.mem i μ <;> by_cases jm:M.mem j μ <;> simp [im,jm,KP.mem_irrefl_d K d]
#print axioms vp_presented_truncate
end UltimateL.RouteCol
