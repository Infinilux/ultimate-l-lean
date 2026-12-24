import RouteAActualRoot
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private abbrev Tiles := Σ n : Nat, {φ : Formula 1 n // φ.FreeClosed}
private def allRuds : List Rd_sym := [.pair,.diff,.prod,.mid,.last,.union,.range,.mem,.fibers,.opair,.triple,.adj,.fiber]
private def allTapes : List TapeKind := [.pair,.seq,.syn]
private noncomputable def rTile (k : Rd_sym) : Tiles := ⟨3,rt_exists_m 1 (rudTile k),(rt_exists_closed_l _).mpr (rudTileCl k)⟩
private noncomputable def tTile (k : TapeKind) : Tiles := ⟨3,tapeFormula k,tapeCl k⟩
private noncomputable def coreTile : Fin 8 → Tiles := fun i => [
 ⟨1,ordTile,ordTileCl⟩,⟨1,rt_exists_m 1 sucTile,(rt_exists_closed_l _).mpr sucTileCl⟩,
 ⟨2,rt_exists_m 2 jaTile,(rt_exists_closed_l _).mpr jaTileCl⟩,
 ⟨2,rt_exists_m 3 coverTile,(rt_exists_closed_l _).mpr coverTileCl⟩,
 ⟨2,rt_exists_m 5 basisTile,(rt_exists_closed_l _).mpr basisTileCl⟩,
 ⟨7,finiteCellFormula kpair_convention_l,finiteCellFormula_closed⟩,⟨5,rankQuery,rankClosed⟩,⟨3,fnQuery,fnClosed⟩].get i
private noncomputable def TilesAll := (List.ofFn coreTile ++ allRuds.map rTile) ++ allTapes.map tTile
noncomputable def allQueries : Lr_family := ⟨2,ghDiffQuery⟩ :: TilesAll.flatMap (fun p=>ghPureQueries p.2.val p.2.property)
theorem allQueries_ne : allQueries ≠ [] := by apply List.cons_ne_nil

/-- One actual N-set-coded recurrent operation sequence supplies every
specific named formula of both Ready and the fixed-root computation. -/
theorem make_real_menu {w f g z o U R Cs : M.Domain}
    (hw : M.IsOmega w) (zw : M.mem z w) (ow : M.mem o w) (zo : o≠z)
    (idx : Kc_index_d J w f g) (dc : Dc_d J w) (cs : M.IsSetFunctionFromTo J Cs w U)
    (witness : ∀ q∈allQueries,∀ i,M.mem i w → ∀ C,Rd_entry_d i C Cs →
      ∃ nc : Nonempty {x // M.mem x C}, M.TransitiveSet C ∧ Rd_closed_d C ∧
        ∃ G,M.mem G U ∧ TypedTask Z C R G ∧ Responds (R:=R) nc q.2 G) :
    ∃ Ops,M.IsSetFunctionFromTo J Ops w U ∧
      (∀ i G,Rd_entry_d i G Ops → ∃ C,M.mem C U ∧ TypedTask Z C R G) ∧
      (∀ i C,Rd_entry_d i C Cs → ∀ nc : Nonempty {x // M.mem x C},
       ∃ G,Recurrent w Ops G ∧ Responds (R:=R) nc ghDiffQuery G) ∧
      ReadyMenu Cs w Ops R ∧ RootMenu Cs w Ops R := by
  obtain ⟨Ops,op,sc,resp⟩ := finite_task_menu Z hw zw ow zo idx dc cs allQueries allQueries_ne witness
  have serves (t : Tiles) (h : t∈TilesAll) : Served Cs w Ops R t.2.val t.2.property :=
    fun i C ic nc q hq => resp i C ic nc q (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t,h,hq⟩))
  have core (i : Fin 8) := serves (coreTile i) (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  have rud (k : Rd_sym) : k∈allRuds := by cases k <;> simp [allRuds]
  have tape (k : TapeKind) : k∈allTapes := by cases k <;> simp [allTapes]
  refine ⟨Ops,op,sc,fun i C ic nc=>resp i C ic nc _ (.head _),
     ⟨core 0,core 1,core 2,core 3,core 4⟩,?_,?_,core 5,core 6,core 7⟩
  · exact fun k => serves (rTile k) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k,rud k,rfl⟩)))
  · exact fun k => serves (tTile k) (List.mem_append_right _ (List.mem_map.mpr ⟨k,tape k,rfl⟩))

/-- Add a finite list of source witnesses without replacing the cofinal
cell schedule. Entire interleaved parameter list belongs to N; each entry to U. -/
theorem finite_names {w f g z o U Cs : M.Domain}
    (hw : M.IsOmega w) (zw : M.mem z w) (ow : M.mem o w) (zo : o≠z)
    (idx : Kc_index_d J w f g) (cs : M.IsSetFunctionFromTo J Cs w U)
    (L : List M.Domain) (inU : ∀ x∈L,M.mem x U) :
    ∃ D,M.IsSetFunctionFromTo J D w U ∧ (∀x,Hit Cs x → Hit D x) ∧ ∀x∈L,Hit D x := by
  induction L with
  | nil => exact ⟨Cs,cs,fun _ h=>h,by simp⟩
  | cons a L ih =>
    obtain ⟨B,bf,keep,names⟩ := ih (fun x h=>inU x (List.mem_cons_of_mem _ h))
    obtainₛ (point) A,af,read := ⟪i ∈ w ↦ t ∈ U | t=a⟫ using J
    case bound => intro i t _ eq; exact eq ▸ inU a (.head _)
    obtain ⟨D,df,dr⟩ := interleave Z hw zw ow zo idx bf af
    refine ⟨D,df,fun x h=>(dr x).mpr (.inl (keep x h)),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e|h
    · subst x; exact (dr a).mpr (.inr ⟨z,(read z a).mpr ⟨zw,rfl⟩⟩)
    exact (dr x).mpr (.inl (names x h))
#print axioms make_real_menu
#print axioms finite_names
end UltimateL.RouteA
