import RouteAReady
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
noncomputable def rudTile (k : Rd_sym) : Formula 1 (3+1) := rd_graph_m k (.bound 1) (.bound 2) (.bound 3) (.bound 0)
theorem rudTileCl (k) : (rudTile k).FreeClosed := rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl
theorem rudTileD (k) : (rudTile k).IsDelta0 := rd_graph_delta_l ..
def RudMenu (Cs w Ops R : M.Domain) : Prop := ∀ k,Served Cs w Ops R (rt_exists_m 1 (rudTile k))
    ((rt_exists_closed_l _).mpr (rudTileCl k))

/-- Any named source chart cell C is rudimentarily closed after actual collapse.
The derivation uses the same finite query closure (13 concrete operations),
not a recursive assumption on the target cell. -/
theorem image_rud {U H T P Cs w Ops R h0 : M.Domain} (sys : System Z U H T P Cs w Ops R h0)
    (stock : RudMenu Cs w Ops R) {i C D} (ic : Rd_entry_d i C Cs) (cd : Rd_entry_d C D P) :
    Rd_closed_d D := by
  let tc := (sys.cells i C ic).1
  let rc := (sys.cells i C ic).2
  let dt := (sys.iso.function.bound_l cd).2
  obtain ⟨td,W,Q,wr,_,_⟩ := restrict_collapse_cell Z sys.tt sys.iso tc cd
  have pre {y} (yd : M.mem y D) : ∃ a,Rd_entry_d a y P ∧ M.mem a C := by
    obtain ⟨a,ay⟩ := sys.iso.onto y (sys.tt D dt y yd)
    exact ⟨a,ay,(sys.iso.member _ _ _ _ ay cd).mpr yd⟩
  intro k a' b' c' ad bd cd' v' fv'
  obtain ⟨a,pa,ac⟩ := pre ad
  obtain ⟨b,pb,bc⟩ := pre bd
  obtain ⟨c,pc,cc⟩ := pre cd'
  obtain ⟨v,fv⟩ := rd_fun_exists_l K k a b c
  let ρ : Env M 3 := ⟨fun t => [a,b,c].get t,fun _ => a⟩
  let η : Env M 3 := ⟨fun t => [a',b',c'].get t,fun _ => a'⟩
  have inside : ∀j,M.mem (ρ.bound j) C := Fin.cases ac (Fin.cases bc (Fin.cases cc (fun j=>j.elim0)))
  have map : ∀j,Rd_entry_d (ρ.bound j) (η.bound j) P := Fin.cases pa (Fin.cases pb (Fin.cases pc (fun j=>j.elim0)))
  obtain ⟨nc,nd,e,u,vals,cmp⟩ := paired_cell_formula Z sys.tt sys.iso tc rc cd sys.pairH sys.apps
     a ac (sys.iso.function.bound_l pa).1 (rt_exists_m 1 (rudTile k)) ((rt_exists_closed_l _).mpr (rudTileCl k))
     (stock k i C ic) ρ.bound η.bound inside map
  have yes := (bounded_block_read tc nc (rudTile k) (rudTileCl k) (rudTileD k) e ρ (fun j=>(vals j).1)).mpr
    ⟨fun _ => v,fun _ => rc k a b c ac bc cc v fv,(rd_graph_sat_l K _ _ _ _ _ _).mpr fv⟩
  obtain ⟨v',vd,vok⟩ := (bounded_block_read td nd (rudTile k) (rudTileCl k) (rudTileD k) u η
    (fun j=>(vals j).2)).mp (cmp.mp yes)
  exact (rd_fun_unique_l K.1 ((rd_graph_sat_l K _ _ _ _ _ _).mp vok) fv') ▸ vd 0

/-- Finite lists of old U-elements and arbitrary target T-elements fit
in one paired chart C,D=πC. The target witnesses may be new to all
previous cells; their source preimages exist in H (not necessarily C). -/
theorem twin_cover {U H T P Cs w Ops R h0 : M.Domain} (sys : System Z U H T P Cs w Ops R h0)
    (L L' : List M.Domain) (all : ∀x∈L,M.mem x U) (all' : ∀x∈L',M.mem x T) :
    ∃ i C D,Rd_entry_d i C Cs ∧ Rd_entry_d C D P ∧ M.mem h0 C ∧
      (∀x∈L,M.mem x C) ∧ ∀x∈L',M.mem x D := by
  classical
  let pre (x : M.Domain) := if h : M.mem x T then Classical.choose (sys.iso.onto x h) else h0
  have ppre (x : M.Domain) (xt : M.mem x T) : Rd_entry_d (pre x) x P := by
    simpa only [pre,dite_eq_left xt] using Classical.choose_spec (sys.iso.onto x xt)
  obtain ⟨i,C,ic,inc⟩ := sys.cover (h0 :: (L ++ L'.map pre)) (fun x hx => by
    rcases List.mem_cons.mp hx with e|h
    · exact e ▸ sys.sub h0 sys.ht
    rcases List.mem_append.mp h with h|h
    · exact all x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact sys.sub _ (sys.iso.function.bound_l (ppre y (all' y hy))).1)
  obtain ⟨D,_,cd⟩ := sys.iso.function.2.1 C (sys.names i C ic)
  refine ⟨i,C,D,ic,cd,inc _ (.head _),fun x hx=>inc _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)),?_⟩
  intro y hy
  exact (sys.iso.member _ _ _ _ (ppre y (all' y hy)) cd).mp
    (inc _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩))))

theorem target_rud {U H T P Cs w Ops R h0 : M.Domain} (sys : System Z U H T P Cs w Ops R h0)
    (stock : RudMenu Cs w Ops R) : Rd_closed_d T := by
  intro k a b c at' bt ct v fv
  obtain ⟨i,C,D,ic,cd,_,_,ins⟩ := twin_cover Z sys [] [a,b,c] (by simp) (by simpa only [List.forall_mem_cons,List.not_mem_nil, false_implies,implies_true,and_true] using And.intro at' (And.intro bt ct))
  exact sys.tt D (sys.iso.function.bound_l cd).2 v (image_rud Z sys stock ic cd k a b c
      (ins a (by simp)) (ins b (by simp)) (ins c (by simp)) v fv)

#print axioms image_rud
#print axioms twin_cover
#print axioms target_rud
end UltimateL.RouteA
