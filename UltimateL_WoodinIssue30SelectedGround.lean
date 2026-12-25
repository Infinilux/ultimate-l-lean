import UltimateL_WoodinIssue30ProductLadder
/-!
# The simultaneous elementary comparison retains the prescribed tower condition

The old simultaneous construction is strengthened at the point where
it formerly forgot the tower filter. Both traces come from the same
coordinates and the same full-match witnesses.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theorem sample_with_ladder (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
    (rank : V_d I Λ V) (cond : Ct_cond_d I w V b)
    (cof : Unbounded C Λ) (ψ : Rt_form_m 4) (pack : M.Domain) (Φ : List Lr_formula) :
    ∃ s : Sample C w Λ pack Φ, ∃ (a u : s.W.Domain) (G : M.Domain),
      s.π a = b ∧ Ladder s.kw s.u s.j s.n s.l a u s.H G := by
  obtain ⟨R,build⟩ := actual_full_match C hw lim wl rank cond cof ψ
  obtain ⟨θ,H,χ,L,B,X,Y,_,px,_,_,_,_,D,s,Q,qs,act,A,P,S,G,matchG,_⟩ := build pack (identityQ :: Φ)
  have tests : ∀ q ∈ identityQ :: Φ, q ∈ reflectList R
      (towerQuestions ++ (realQuestions ++ (tableQ :: (ordinaryQuestions ++ (identityQ :: Φ))))) :=
    fun q h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
        (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h))))))))))
  obtain ⟨x,eq⟩ := (s.ground.range _).mp px
  have omega := D.ground.unique_l (s.gp D.wLeft) (D.ground.omega_l Z hw)
  have keep : s.j D.wLeft = D.wRight := by
    apply Subtype.ext
    apply D.tower.inj_l (s.gs _)
    rw [s.triangle,omega]
    exact D.tower.omega_l Z hw
  have kk := (KPi.models_iff_l.mp D.tower.native).1
  refine ⟨⟨D.left,D.right,s.native,kk,D.groundMap,D.towerMap,s.π,s.σ,s.j,
    (fun q h => s.ground.sat _ (tests q (List.mem_cons_of_mem _ h))),(fun q h => s.factor.sat _ (tests q (List.mem_cons_of_mem _ h))),
    s.triangle,D.wLeft,s.stages.l,x,omega,s.stages.parameters.2.1,eq,D.W,?_,D.J,
    D.graph.1,s.gj,A,P,S,G,matchG.whole,matchG.proper,matchG.generic,Q,?_,?_⟩,s.stages.a,s.stages.u,s.G,
    s.stages.parameters.2.2.2,s.ladder matchG hw qs (tests _ (List.mem_cons_self ..)) act⟩
  · exact fun y => ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,eq⟩ => eq ▸ x.property⟩
  · rw [keep]
    exact act
  · exact fun z => (matchG.exact z).trans (and_congr_right fun _ => s.tables)

variable {C} (U : Ultra Index) (s : ∀ i : Index, Sample C w Λ pack i)
local_alias "W" => fun i => (s i).W
local_alias "K" => fun i => (s i).K
local_alias "N" => Constant M
local_alias "W'" => U.product W
local_alias "K'" => U.product K
local_alias "N'" => U.product N
local_alias "u" => U.productFull (fun i => (s i).u)
local_alias "v" => U.productFull (fun i => (s i).v)
local_alias "π" => U.liftMap (fun i => (s i).π)
local_alias "σ" => U.liftMap (fun i => (s i).σ)
local_alias "j" => U.liftMap (fun i => (s i).j)
local_alias "n₀" => U.give W (fun i => (s i).n)
local_alias "l₀" => U.give W (fun i => (s i).l)
local_alias "Q₀" => U.give K (fun i => (s i).Q)
local_alias "H₀" => U.give N (fun i => (s i).H)
local_alias "P₀" => U.give W (fun i => (s i).P)
local_alias "R₀" => U.give W (fun i => (s i).R)
local_alias "G₀" => fun p => N'.mem (u.map p) H₀

include C s in
theorem lift_ladders (fine : ∀ q, U.large (fun i => q ∈ i))
    (a m : Ultra.Row W) (G : Ultra.Row N) (start : ∀ i, (s i).π (a i) = b)
    (ladders : ∀ i, Ladder (s i).kw (s i).u (s i).j (s i).n (s i).l (a i) (m i) (s i).H (G i)) :
    ∃ F : TwinGround M w Λ pack, ∃ (x y : F.W.Domain) (L : F.N.Domain),
      F.π x = F.μ b ∧ Ladder (ZF.modelsKP (ZFC.models_zf_l F.cw)) F.u F.j F.n F.l x y F.H L := by
  have cn := ambient C U
  have ground : Elementary π := finite_to_el U fine (fun i => (s i).π) (fun i => (s i).ground)
  have factor : Elementary σ := finite_to_el U fine (fun i => (s i).σ) (fun i => (s i).factor)
  have cw := downward (U.product_ext W (fun i => (s i).kw.1)) cn ground
  have ck := downward (U.product_ext K (fun i => (s i).kk.1)) cn factor
  have kw := ZF.modelsKP (ZFC.models_zf_l cw)
  let A := U.give W (fun i => (s i).A)
  have std : Standard kw n₀ l₀ A P₀ R₀ :=
    (U.row_standard W (fun i => (s i).kw) kw _ _ _ _ _).mpr (U.all fun i => (s i).poset)
  have real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ck))) (j n₀) Q₀ :=
    (actual_sat_l (ZFC.models_zf_l ck) _).mp (joined_actual U s)
  exact ⟨⟨N',W',K',cn,cw,ck,diagonal U M,π,σ,j,diagonal_el U M,ground,factor,
    joined_triangle U s,u,v,n₀,l₀,U.give W (fun i => (s i).x),
    (U.give_eq N).mpr (U.all fun i => (s i).omega),
    (U.give_eq N).mpr (U.all fun i => (s i).height),
    (U.give_eq N).mpr (U.all fun i => (s i).packed),
    U.give N (fun i => (s i).X),U.row_range W N (fun i => (s i).u)
      (fun i => (s i).X) (fun i => (s i).range),
    U.give N (fun i => (s i).J),joined_function U s,joined_graph U s,
    A,P₀,R₀,H₀,(as_standard _).mp std,joined_sub U s,joined_gen U s,Q₀,real,
    joined_match U s kw⟩,U.give W a,U.give W m,U.give N G,(U.give_eq N).mpr (U.all start),
    U.row_ladder W N (fun i => (s i).u) K (fun i => (s i).j) (fun i => (s i).kw) kw
      (fun i => (s i).n) (fun i => (s i).l) a m (fun i => (s i).H) G ladders⟩

theorem selected_ground (C : M.Models ZFC) (hw : M.IsOmega w)
    (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
    (rank : V_d I Λ V) (cond : Ct_cond_d I w V b)
    (cof : Unbounded C Λ) (ψ : Rt_form_m 4) (pack : M.Domain) :
    ∃ F : TwinGround M w Λ pack, ∃ (x y : F.W.Domain) (L : F.N.Domain),
      F.π x = F.μ b ∧ Ladder (ZF.modelsKP (ZFC.models_zf_l F.cw)) F.u F.j F.n F.l x y F.H L := by
  obtain ⟨U,fine⟩ := fine_lists Lr_formula
  obtain ⟨s,p⟩ := Classical.axiomOfChoice (sample_with_ladder C hw lim wl rank cond cof ψ pack)
  obtain ⟨a,p⟩ := Classical.axiomOfChoice p
  obtain ⟨m,p⟩ := Classical.axiomOfChoice p
  obtain ⟨G,p⟩ := Classical.axiomOfChoice p
  exact lift_ladders U s fine a m G (fun i => (p i).1) (fun i => (p i).2)

#print axioms sample_with_ladder
#print axioms lift_ladders
#print axioms selected_ground
end UltimateL.Intro.WeakCollapse.Steel66
