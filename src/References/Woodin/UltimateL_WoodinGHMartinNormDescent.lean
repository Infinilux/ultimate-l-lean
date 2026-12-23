import UltimateL_WoodinGHMartinNormValues
import UltimateL_WoodinGHSelectedDelays
import UltimateL_WoodinGHResponseEquations

/-! No internal infinite descent for the actual Martin–Moschovakis comparison
game. Failed comparisons supply one-turn delayed responses; a countable
choice of real codes selects them, and the internal delayed fixed-point
theorem plays them all simultaneously. The original norm would strictly
decrease along the resulting actual sequence of values. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Category
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMSFalling / ghMSFalling_m (w R n σ e V H t f) in M using Z,J,Z.1 :=
  ⟪GhOneDelay(w,R,f) ∧ ∃ s ∈ w, Formula.satisfies_isSuccessor_iff(s,t) ∧ ∃ α β,
    rd_entry0_sat_l(t,α,H) ∧ rd_entry0_sat_l(s,β,H) ∧ ∀ y ∈ R, ∀ x ∈ R,
      rd_entry0_sat_l(y,x,f) → ∀ i j, GhMSValue(w,R,n,σ,e,α,V,x,i) → GhMSValue(w,R,n,σ,e,β,V,y,j) → j ∈ i⟫

variable {w R I E O n σ e A κ V B H : M.Domain}
  (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
  (num : M.IsSetFunctionFromTo J e I w) (clock : GhExactClock Z w E O)
  (ad : AD_d J) (cc : Rcc_d J w R) (nw : M.mem n w)
  (sf : Fn0_d w w σ) (norm : Fn0_d A κ V) (ok : M.IsOrdinal κ)
  (codes : ∀ α, M.mem α B → Fn0_d w w α ∧ GhMSGood (M:=M) w R e A α)
  (seq : Fn0_d w B H)
  (fail : ∀ t s α β, M.SuccessorOf s t → Rd_entry_d t α H → Rd_entry_d s β H →
    ¬ GhMSNormLE Z w R I n σ e α β V E O)

include real fs num clock ad nw sf norm ok codes seq fail in
private theorem ms_falling {t : M.Domain} (tw : M.mem t w) :
    ∃ f, GhMSFalling Z w R n σ e V H t f := by
  obtain ⟨s,st,sw⟩ := real.1.1.2 t tw
  obtain ⟨α,ab,tα⟩ := seq.2.1 t tw
  obtain ⟨β,bb,sβ⟩ := seq.2.1 s sw
  obtain ⟨af,ag⟩ := codes α ab
  obtain ⟨bf,bg⟩ := codes β bb
  obtain ⟨h,hf,hr⟩ := gh_martin_comparison_values Z real fs num nw sf norm af ag
  obtain ⟨k,kf,kr⟩ := gh_martin_comparison_values Z real fs num nw sf norm bf bg
  obtain ⟨f,slow,strict⟩ := gh_martin_failed_norm_strict Z real fs num clock norm hf kf hr kr ad ok af bf
    (fail t s α β st tα sβ)
  exact ⟨f,slow,s,sw,st,α,β,tα,sβ,fun y yr x xr yx i j xi yj =>
    strict y x i j yx ((hr _ _).mpr ⟨xr,xi⟩) ((kr _ _).mpr ⟨yr,yj⟩)⟩

include real cc in
private theorem ms_select_falling (each : ∀ t, M.mem t w → ∃ f, GhMSFalling Z w R n σ e V H t f) :
    ∃ Y F, M.IsSetFunctionFromTo J F w Y ∧ ∀ t f, Rd_entry_d t f F → GhMSFalling Z w R n σ e V H t f := by
  obtain ⟨b,basis⟩ := basis_exists Z real
  obtain ⟨Y,space⟩ := ZF.exists_functionSpace Z J R R
  let v := b.w
  let T := b.T
  let U := b.U
  let V' := b.V
  let E' := b.E
  let d := b.d
  obtainₛ W,union := ⟪w ∪ R⟫
  obtainₛ C,_rel,read := ⟪i,c ∈ W | ∃ f ∈ Y,
    GhDelayedGraphCode(v,R,T,U,V',E',d,c,f) ∧ GhMSFalling(w,R,n,σ,e,V,H,i,f)⟫ using J
  have total i (iw : M.mem i w) : ∃ c, M.mem c R ∧ Rd_entry_d i c C := by
    obtain ⟨f,fall⟩ := each i iw
    have slow := fall.1
    have fw : b.w=w := basis.reals.1.eq_l Z.1 real.1
    have map : Map (M:=M) w R f := by
      refine ⟨fn0_of_function_l K slow.1,?_⟩
      intro x xr y yr xy k kw
      obtain ⟨l,lk,lw⟩ := real.1.1.2 k kw
      exact ⟨k,kw,fun x' xr' y' yr' xy' near =>
        slow.2 k kw l lw lk x xr x' xr' y yr y' yr' xy xy' near k lk.predecessor_mem⟩
    have cont := (gh_continuous_iff_prefix_map Z basis.reals basis.finite).mpr (fw.symm ▸ map)
    obtain ⟨c,cr,code⟩ := continuous_baire_graph_real_code Z basis cont
    exact ⟨c,cr,(read i c).mpr ⟨(union i).mpr (.inl iw),(union c).mpr (.inr cr),f,(space f).mpr slow.1,
      (fun x xr y yr => code x xr y yr x xr),fall⟩⟩
  obtain ⟨Q,qf,pass⟩ := cc w C (fun _ => id) total
  obtainₛ F,ff,fr := ⟪i ∈ w ↦ f ∈ Y | f ∈ Y ∧ ∃ c ∈ R, rd_entry0_sat_l(i,c,Q) ∧
    GhDelayedGraphCode(v,R,T,U,V',E',d,c,f) ∧ GhMSFalling(w,R,n,σ,e,V,H,i,f)⟫ using J
  case total =>
    intro i iw
    obtain ⟨c,cr,ic⟩ := qf.2.2 i iw
    obtain ⟨_,_,f,fy,code,fall⟩ := (read i c).mp (pass i c ic)
    exact ⟨f,fy,c,cr,ic,code,fall⟩
  case unique =>
    rintro i _ f g ⟨fy,c,_,ic,u,_⟩ ⟨gy,c',_,ic',v',_⟩
    obtain rfl := qf.1.2 _ _ _ ic ic'
    have ff := (space f).mp fy
    have gf := (space g).mp gy
    apply ff.1.1.eq_of_pairMember_iff Z.1 gf.1.1
    intro x y
    refine ⟨fun xy => ?_,fun xy => ?_⟩
    · have xr := ff.input_mem_of_pairMember xy
      have yr := ff.output_mem_of_pairMember xy
      exact (v' x xr y yr).mp ((u x xr y yr).mpr xy)
    · have xr := gf.input_mem_of_pairMember xy
      have yr := gf.output_mem_of_pairMember xy
      exact (u x xr y yr).mp ((v' x xr y yr).mpr xy)
  refine ⟨Y,F,ff,?_⟩
  intro i f a
  obtain ⟨_,_,_,_,_,_,law⟩ := (fr i f).mp a
  exact law

include real fs num clock ad cc nw sf norm ok codes seq fail in
set_option maxHeartbeats 1800000 in
theorem gh_martin_comparison_no_descent : False := by
  obtain ⟨Y,F,ff,edges⟩ := ms_select_falling Z real cc (fun _ => ms_falling Z real fs num clock ad nw sf norm ok codes seq fail)
  have funs i f (a : Rd_entry_d i f F) := (edges i f a).1.1
  obtain ⟨L,lf,play⟩ := gh_solve_response_equations Z real ff funs (by
    intro i f p q x x' y y' a pw sp xy xy' near
    obtain ⟨q',sp',qw⟩ := real.1.1.2 p pw
    obtain rfl := sp.eq Z.1 sp'
    have fn := funs i f a
    exact (edges i f a).1.2 p pw q qw sp x (fn.input_mem_of_pairMember xy) x' (fn.input_mem_of_pairMember xy')
      y (fn.output_mem_of_pairMember xy) y' (fn.output_mem_of_pairMember xy') xy xy' near)
  obtainₛ D,dr := ⟪i ∈ κ | ∃ t ∈ w, ∃ α x, rd_entry0_sat_l(t,α,H) ∧ rd_entry0_sat_l(t,x,L) ∧
    GhMSValue(w,R,n,σ,e,α,V,x,i)⟫
  have atRow t (tw : M.mem t w) : ∃ α x i, Rd_entry_d t α H ∧ Rd_entry_d t x L ∧ M.mem i κ ∧
      GhMSValue Z w R n σ e α V x i := by
    obtain ⟨α,ab,ta⟩ := seq.2.1 t tw
    obtain ⟨af,ag⟩ := codes α ab
    obtain ⟨h,hf,hr⟩ := gh_martin_comparison_values Z real fs num nw sf norm af ag
    obtain ⟨x,xr,tx⟩ := lf.2.2 t tw
    obtain ⟨i,ik,xi⟩ := hf.2.1 x xr
    exact ⟨α,x,i,ta,tx,ik,((hr x i).mp xi).2⟩
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨a₀,x₀,i₀,za,zx,iκ,v₀⟩ := atRow z zw
  obtain ⟨i,ins,low⟩ := KP.mem_minimal_exists_d K ⟨i₀,(dr i₀).mpr ⟨iκ,z,zw,a₀,x₀,za,zx,v₀⟩⟩
  obtain ⟨_,t,tw,α,x,ta,tx,vx⟩ := (dr i).mp ins
  obtain ⟨s,st,sw⟩ := real.1.1.2 t tw
  obtain ⟨β,y,j,sb,sy,jκ,vy⟩ := atRow s sw
  obtain ⟨f,_,tf⟩ := ff.2.2 t tw
  obtain ⟨slow,s',_,st',α',β',ta',sb',edge⟩ := edges t f tf
  have eqs := st'.eq Z.1 st
  subst s'
  have eqa := (fn0_function_l K seq).1.2 _ _ _ ta' ta
  subst α'
  have eqb := (fn0_function_l K seq).1.2 _ _ _ sb' sb
  subst β'
  obtain ⟨x',_,yx⟩ := slow.1.2.2 y (lf.output_mem_of_pairMember sy)
  have eqx := lf.1.2 _ _ _ (play t s f y x' st tf sy yx) tx
  subst x'
  have ji := edge y (lf.output_mem_of_pairMember sy) x (lf.output_mem_of_pairMember tx) yx i j vx vy
  exact low j ((dr j).mpr ⟨jκ,s,sw,β,y,sb,sy,vy⟩) ji

/-- DC is needed only on the actual real codes to turn failure of an internal
minimum into the descending sequence ruled out above. -/
theorem gh_martin_comparison_minimum (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (num : M.IsSetFunctionFromTo J e I w) (clock : GhExactClock Z w E O)
    (ad : AD_d J) (cc : Rcc_d J w R) (dc : DcOnRealSubsets Z w R) (nw : M.mem n w)
    (sf : Fn0_d w w σ) (norm : Fn0_d A κ V) (ok : M.IsOrdinal κ)
    (codes : ∀ α, M.mem α B → Fn0_d w w α ∧ GhMSGood (M:=M) w R e A α)
    (ne : ∃ a, M.mem a B) :
    ∃ α, M.mem α B ∧ ∀ β, M.mem β B → GhMSNormLE Z w R I n σ e α β V E O := by
  apply Classical.byContradiction
  intro no
  obtain ⟨z,zb⟩ := ne
  obtainₛ L,_rel,rd := ⟪a,b ∈ B | ¬ GhMSNormLE(w,R,I,n,σ,e,a,b,V,E,O)⟫ using J
  have step a (ab : M.mem a B) : ∃ b, M.mem b B ∧ Rd_entry_d a b L := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨a,ab,fun b bb => Classical.byContradiction fun notle => bad ⟨b,bb,(rd a b).mpr ⟨ab,bb,notle⟩⟩⟩
  obtain ⟨H,seq,_,chain⟩ := dc B L z (fun a ab => (real.2 a).mpr (fn0_function_l K (codes a ab).1)) zb step
  exact gh_martin_comparison_no_descent Z real fs num clock ad cc nw sf norm ok codes (fn0_of_function_l K seq)
    (fun t s a b st ta sb => ((rd a b).mp (chain t s a b st ta sb)).2.2)

#print axioms gh_martin_comparison_no_descent
#print axioms gh_martin_comparison_minimum
end UltimateL.Intro.RankMarker
