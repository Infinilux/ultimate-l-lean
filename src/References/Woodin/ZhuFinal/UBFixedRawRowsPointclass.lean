import UBFixedRawRowsRealSyntax
import OrdinalComparatorParamPC
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1700000
attribute [local irreducible] vpRawRowsHC vpRawRowsReal

theorem vp_raw_rows_pointclass {w R θ z f g A c:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (ze:∀a,¬M.mem a z) (zw:M.mem z w) (idx:Kc_index_d I w f g)
    (sub:M.MemberSubset A R) (pres:GhPresented Z w R θ A) (cr:M.mem c R) (edge:Bool):
    VpTernaryTest Z w R θ (fun p r s=>if edge then VpRawEdgeRows (M:=M) w f g c p r s else VpRawDiagRows (M:=M) w f g c p r s) := by
  intro p r s pn rn sn
  let u:Fin 4→M.Domain:=fun i=>[w,f,g,c].get i
  obtain ⟨wc,rc⟩:=gh_counted_omega_reals Z real.1
  have hc:∀i,Kh_counted_d w (u i):=
    Fin.cases wc (Fin.cases (rc f idx.fst) (Fin.cases (rc g idx.snd) (Fin.cases (rc c (fn0_of_function_l K ((real.2 c).mp cr))) (fun i=>i.elim0))))
  have existsCode i:=actual_hc_name_exists Z real zw idx (hc i)
  let b i:=Classical.choose (existsCode i)
  have br i : M.mem (b i) R:=(Classical.choose_spec (existsCode i)).1
  have names i:Kh_name_d w z f g (b i) (u i):=(Classical.choose_spec (existsCode i)).2
  let vars (x:M.Domain):Fin 3→M.Domain:=fun i=>[p x,r x,s x].get i
  let par:Fin 6→M.Domain:=Fin.cases f (Fin.cases g b)
  have vn:GhVariables (M:=M) w vars:=Fin.cases pn (Fin.cases rn (Fin.cases sn (fun i=>i.elim0)))
  have pr:∀i,M.mem (par i) R:=Fin.cases ((real.2 f).mpr (fn0_function_l K idx.fst))
    (Fin.cases ((real.2 g).mpr (fn0_function_l K idx.snd)) br)
  let slots:Fin 9→Sum (Fin 3) (Fin 6):=Fin.cases (.inl 0) (Fin.cases (.inl 1) (Fin.cases (.inl 2) Sum.inr))
  have pc:=pointclass_parameters Z real ad dc th pres (vpRawRowsReal (vpRawRowsHC edge)) 6 3 vars vn par pr slots
  apply gh_pc_congr Z pc
  intro x xf
  have pp: M.mem (p x) R:=(real.2 _).mpr (fn0_function_l K (pn.2.2 x xf))
  have rr: M.mem (r x) R:=(real.2 _).mpr (fn0_function_l K (rn.2.2 x xf))
  have ss: M.mem (s x) R:=(real.2 _).mpr (fn0_function_l K (sn.2.2 x xf))
  have eq:(fun i:Fin 9=>(slots i).elim (vars x) par)=Fin.cases (p x) (Fin.cases (r x) (Fin.cases (s x) (Fin.cases f (Fin.cases g b)))):=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _=>rfl))))
  rw [eq]
  refine (vp_raw_rows_real_read Z real dc ze zw idx sub pp rr ss _ u b names).trans ?_
  exact vp_raw_rows_HC_read Z real.1
    (Fin.cases (hc 0) (Fin.cases (hc 1) (Fin.cases (hc 2) (Fin.cases (hc 3)
      (Fin.cases (rc _ (pn.2.2 x xf)) (Fin.cases (rc _ (rn.2.2 x xf)) (Fin.cases (rc _ (sn.2.2 x xf)) (fun i=>i.elim0)))))))) edge

/-- Exact raw finite tests with two presented ordinal labels.
Only the natural deck is a fixed real parameter. -/
theorem vp_raw_rel_bit_pointclass {w R θ f g c F:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (eq:GhBinaryTest Z w R θ (VpRankEq (M:=M) F)) (edge:Bool)
    (rows:VpTernaryTest Z w R θ (fun p r s=>if edge then VpRawEdgeRows (M:=M) w f g c p r s else VpRawDiagRows (M:=M) w f g c p r s)):
    VpTernaryTest Z w R θ (fun p a b=>VpRawRelBit (M:=M) w R f g c F p a b edge) := by
  intro p a b pn an bn
  obtain ⟨l,r,co⟩:=gh_coordinates Z real
  apply gh_pc_ex Z real ad dc th co (body:=fun x u=>∃v,M.mem v R∧
    (if edge then VpRawEdgeRows w f g c (p x) u v else VpRawDiagRows w f g c (p x) u v)∧
      VpRankEq F u (a x)∧VpRankEq F v (b x))
  apply gh_pc_ex Z real ad dc th co (body:=fun x v=>
    (if edge then VpRawEdgeRows w f g c (p (l x)) (r x) v else VpRawDiagRows w f g c (p (l x)) (r x) v)∧
      VpRankEq F (r x) (a (l x))∧VpRankEq F v (b (l x)))
  have pp : GhRealName (M:=M) w (fun x=>p (l x)) := gh_real_comp Z real pn co.1
  have aa : GhRealName (M:=M) w (fun x=>a (l x)) := gh_real_comp Z real an co.1
  have bb : GhRealName (M:=M) w (fun x=>b (l x)) := gh_real_comp Z real bn co.1
  have p₂ : GhRealName (M:=M) w (fun x=>p (l (l x))) := gh_real_comp Z real (f:=fun x=>p (l x)) (g:=l) pp co.1
  have a₂ : GhRealName (M:=M) w (fun x=>a (l (l x))) := gh_real_comp Z real (f:=fun x=>a (l x)) (g:=l) aa co.1
  have b₂ : GhRealName (M:=M) w (fun x=>b (l (l x))) := gh_real_comp Z real (f:=fun x=>b (l x)) (g:=l) bb co.1
  have r₁ : GhRealName (M:=M) w (fun x=>r (l x)) := gh_real_comp Z real co.2.1 co.1
  exact gh_pc_and Z real ad dc th (rows p₂ r₁ co.2.1)
    (gh_pc_and Z real ad dc th (eq r₁ a₂) (eq co.2.1 b₂))

#print axioms vp_raw_rows_pointclass
#print axioms vp_raw_rel_bit_pointclass
end UltimateL.RouteCol
