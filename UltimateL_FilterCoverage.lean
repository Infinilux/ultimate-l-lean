import UltimateL_FilterRun

/-!
# Ground trees cover every real in the generic extension

A lifted generic chooses one side of the open-set certificate. Within
that cone it meets the dense set for every internal coordinate and
reads the appropriate digit. The run is made in the extension; the
finite segments are checked against the *ground* tree.
-/
namespace UltimateL.Sealing.FMW
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro
universe u v
variable {M : Structure.{u}} {w R A H L N X τ f : M.Domain}


variable {B D D' Y F G T P U K W Q J : M.Domain}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section Transfer
variable {E : Structure.{v}} (ZE : E.Models ZF) (e : FullMap M E)
local_alias "I'" => kp_pair_l (ZF.modelsKP ZE)

theorem refines_image (l : Refines (M := M) H L)
    (rel : ∀ p, M.mem p L → ∃ a b, KPair_d M p a b) :
    Refines (M := E) (e.map H) (e.map L) := by
  have rows := image_entries_l e.map e.full rel
  constructor
  · intro y yy
    obtain ⟨h,hh,rfl⟩ := (e.full H y).mp yy
    exact (rows _ _).mpr ⟨h,h,l.refl h hh,rfl,rfl⟩
  · intro a b d ab bd
    obtain ⟨x,y,xy,rfl,rfl⟩ := (rows _ _).mp ab
    obtain ⟨y',z,yz,eq,rfl⟩ := (rows _ _).mp bd
    have := e.inj eq
    subst y'
    exact (rows _ _).mpr ⟨x,z,l.trans xy yz,rfl,rfl⟩

include Z ZE in
theorem track_pull {s} (path : Track (M := E) (e.map L) (e.map G) (e.map s)) :
    Track (M := M) L G s := by
  have rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1
  refine ⟨fun i y iy => (rd _ _ _).mpr (path.1 _ _ ((rd _ _ _).mp iy)),?_⟩
  intro i k y z j h b a lt iy kz yh za
  exact (rd _ _ _).mpr (path.2 _ _ _ _ _ _ _ _ ((e.full k _).mpr ⟨i,lt,rfl⟩)
    ((rd _ _ _).mp iy) ((rd _ _ _).mp kz)
    (image_kpair_l e.map e.full yh) (image_kpair_l e.map e.full za))

include Z ZE in
theorem branch_image {q} (tree : WordTree (M := M) L G F T)
    (path : Track (M := E) (e.map L) (e.map G) q) :
    Branch_d (M := E) (e.map F) (e.map T) q := by
  intro t ht sub
  obtain ⟨s,hs,rfl⟩ := (e.full F t).mp ht
  have sT := (tree.read s).mpr ⟨hs,track_pull Z ZE e (track_restrict path sub)⟩
  exact (e.full T _).mpr ⟨s,sT,rfl⟩
end Transfer

section Ground
variable (l : Refines (M := M) H L) (s : Space (M := M) w R H L N X τ f)
    {J₀ : M.Domain → Prop} (hits : Hits (M := M) H L J₀)
    (filter : ReadingFilter (M := M) w H L N J₀)

include Z l s hits in
theorem choose_side (hD : M.mem D τ)
    (comp : ∀ x, M.mem x D' ↔ M.mem x X ∧ ¬ M.mem x D) :
    ∃ h, J₀ h ∧ (Inside (M := M) X h D ∨ Inside (M := M) X h D') := by
  obtainₛ A',read := ⟪h ∈ H | Inside(X,h,D) ∨ Inside(X,h,D')⟫
  have dense h (hh : M.mem h H) :
      ∃ k, M.mem k H ∧ Rd_entry_d (M := M) k h L ∧ M.mem k A' := by
    obtain ⟨k,hk,kh,alt⟩ := s.side_refine l hh hD comp
    exact ⟨k,hk,kh,(read k).mpr ⟨hk,alt⟩⟩
  obtain ⟨h,hg,ha⟩ := hits A' dense
  exact ⟨h,hg,((read h).mp ha).2⟩

include l s hits filter in
theorem next_decision (alphabet : M.IsCartesianProduct I Y w H)
    (marks : Marked (M := M) w H L N X B D Y G)
    (dense : DenseSequence (M := M) w τ B)
    {a i j} (ha : J₀ a) (inside : Inside (M := M) X a D)
    (hi : M.mem i w) (hj : M.mem j w)
    (digit : ∃ b, J₀ b ∧ Digit (M := M) N b i j) :
    ∃ y, M.mem y Y ∧ ∃ h, J₀ h ∧ Rd_entry_d (M := M) h a L ∧
      KPair_d M y j h ∧ Rd_entry_d (M := M) i y G := by
  obtain ⟨O,hO,io⟩ := dense.1.2.1 i hi
  obtainₛ A',read := ⟪h ∈ H | Inside(X,h,O)⟫
  have den h (hh : M.mem h H) :
      ∃ k, M.mem k H ∧ Rd_entry_d (M := M) k h L ∧ M.mem k A' := by
    obtain ⟨k,hk,kh,hO'⟩ := s.dense_refine Z l hh hO (dense.2 i hi O hO io)
    exact ⟨k,hk,kh,(read k).mpr ⟨hk,hO'⟩⟩
  obtain ⟨k,gk,ka⟩ := hits A' den
  obtain ⟨b,gb,bd⟩ := digit
  obtain ⟨p,gp,pk,pb⟩ := filter.meet _ gk _ gb
  obtain ⟨h,gh,hp,ha'⟩ := filter.meet _ gp _ ha
  have hh := filter.mem h gh
  obtain ⟨y,pair⟩ := I.total j h
  have hy := (alphabet y).mpr ⟨j,hj,h,hh,pair⟩
  refine ⟨y,hy,h,gh,ha',pair,(marks.read i y).mpr ⟨hi,hy,j,hj,h,hh,pair,
    ⟨b,filter.mem b gb,l.trans hp pb,bd⟩,filter.ok h gh,s.downward ha' (filter.mem a ha) inside,?_⟩⟩
  intro O' io'
  have := (fn0_function_l (ZF.modelsKP Z) dense.1).1.2 _ _ _ io io'
  subst O'
  exact s.downward (l.trans hp pk) (filter.mem k gk) (((read k).mp ka).2)

end Ground

section Cone
variable {E : Structure.{v}} (ZE : E.Models ZF) (e : FullMap M E)
local_alias "I'" => kp_pair_l (ZF.modelsKP ZE)

include ZE in
theorem cone_ready
    (l : Refines (M := M) H L) (s : Space (M := M) w R H L N X τ f)
    {J₀ : M.Domain → Prop} (hits : Hits (M := M) H L J₀)
    (filter : ReadingFilter (M := M) w H L N J₀) {V : E.Domain}
    (lift : ∀ y, E.mem y V ↔ ∃ h, J₀ h ∧ e.map h = y)
    (alphabet : M.IsCartesianProduct I Y w H)
    (marks : Marked (M := M) w H L N X B D Y G)
    (dense : DenseSequence (M := M) w τ B)
    {r : E.Domain} (fr : Fn0_d (M := E) (e.map w) (e.map w) r)
    (table : ∀ i, M.mem i w → ∀ j, M.mem j w →
      (Rd_entry_d (M := E) (e.map i) (e.map j) r ↔ ∃ h, J₀ h ∧ Digit (M := M) N h i j))
    {a} (ga : J₀ a) (ins : Inside (M := M) X a D) :
    ∃ W', Ready (M := E) (e.map w) (e.map L) (e.map Y) W' r (e.map G) := by
  let L' := e.map L
  let a' := e.map a
  obtainₛ W',read := ⟪k ∈ V | rd_entry0_sat_l(k,a',L')⟫
  have rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1
  have start := (read a').mpr ⟨(lift a').mpr ⟨a,ga,rfl⟩,(rd _ _ _).mp (l.refl a (filter.mem a ga))⟩
  refine ⟨W',⟨a',start⟩,?_⟩
  intro u hu z hz
  obtain ⟨j',hj',uj⟩ := fr.2.1 u hu
  obtain ⟨j,hj,rfl⟩ := (e.full w j').mp hj'
  obtain ⟨i,hi,rfl⟩ := (e.full w u).mp hu
  obtain ⟨zV,za⟩ := (read z).mp hz
  obtain ⟨k,gk,rfl⟩ := (lift z).mp zV
  have ka := (rd k a L).mpr za
  have sub := s.downward ka (filter.mem a ga) ins
  obtain ⟨y,hy,h,gh,hk,pair,iy⟩ := next_decision Z l s hits filter alphabet marks dense
    gk sub hi hj ((table i hi j hj).mp uj)
  have eh := (read _).mpr ⟨(lift _).mpr ⟨h,gh,rfl⟩,(rd h a L).mp (l.trans hk ka)⟩
  exact ⟨e.map y,(e.full Y _).mpr ⟨y,hy,rfl⟩,e.map j,e.map h,eh,
    image_kpair_l e.map e.full pair,uj,(rd _ _ _).mp iy,(rd _ _ _).mp hk⟩

end Cone

section Coverage
variable (C : M.Models ZFC) (ord : Cond_order_d M P U P)
    (hw : M.IsOmega w) (slots : M.IsCartesianProduct I K w w)
    (c : Codes (M := M) P U K W Q H J L N)
    (s : Space (M := M) w R H L N X τ f)
    (alphabet : M.IsCartesianProduct I Y w H)
    (dense : DenseSequence (M := M) w τ B) (hD : M.mem D τ)
    (comp : ∀ x, M.mem x D' ↔ M.mem x X ∧ ¬ M.mem x D)
    {G' S : M.Domain}
    (m₀ : Marked (M := M) w H L N X B D Y G)
    (m₁ : Marked (M := M) w H L N X B D' Y G')
    (t₀ : WordTree (M := M) L G F T) (t₁ : WordTree (M := M) L G' F S)
include C ord hw slots c s alphabet dense hD comp m₀ m₁ t₀ t₁

variable {g₀} (g : Generic_d M P U P g₀)
local_alias "E" => extension_l M Z P U P g₀
local_alias "ZE" => preserves_zf_l ord Z g
local_alias "I'" => kp_pair_l (ZF.modelsKP ZE)

include g in
theorem generic_cover (e : FullMap M E) {b} (gb : g₀ b)
    (check : ∀ a t, Check_d M b a t → Qval_d M P U P g₀ t (e.map a)) :
    Cr_tree_total_d ZE (fun i => [e.map w,e.map Y,e.map F,e.map T,e.map S].get i) := by
  intro r fr
  change Fn0_d (M := E) (e.map w) (e.map w) r at fr
  have l := c.order ord
  have el := refines_image e l c.rel
  have eh := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have ey : E.IsCartesianProduct I' (e.map Y) (e.map w) (e.map H) :=
    image_product_l e.map e.inj e.full alphabet
  obtain ⟨v,hv,table⟩ := c.real_table Z ord g e gb check slots r
  have hits := c.hits Z g hv
  have filter := c.reading Z ord g e hv fr table
  obtain ⟨V,lift⟩ := lift_set (H := H) (J := J) Z ord g e gb check v
  obtain ⟨a,ga,side⟩ := choose_side Z l s hits hD comp
  have build {D₀ G₀ T₀} (marks : Marked (M := M) w H L N X B D₀ Y G₀)
      (tree : WordTree (M := M) L G₀ F T₀) (ins : Inside (M := M) X a D₀) :
      Tp_projection_d I' (e.map w) (e.map w) (e.map Y) (e.map F) (e.map T₀) r := by
    obtain ⟨V',ready⟩ :=
      cone_ready Z ZE e l s hits filter lift alphabet marks dense fr table ga ins
    obtain ⟨q,fq,pr,path⟩ := path_exists ZE eh (preserves_zfc_l ord C g) el ey
      (fn0_function_l (ZF.modelsKP ZE) fr) ready
    exact ⟨q,fq,branch_image Z ZE e tree path,pr⟩
  exact side.imp (build m₀ t₀) (build m₁ t₁)

/-- The covering assertion is forced by each positive condition.
The tuple contains actual check names for (ω,Y,F,T,S). -/
theorem forced_cover (count : ∃ enum : Nat → M.Domain, Function.Surjective enum) :
    Cr_force_cover_d (M := M) P U w Y F T S := by
  obtain ⟨enum,onto⟩ := count
  intro b hb ne
  let a : Fin 5 → M.Domain := fun i => [w,Y,F,T,S].get i
  obtain ⟨t,ht⟩ := Classical.axiomOfChoice (fun i : Fin 5 =>
    (zf_check_l M Z hb (a i)).imp fun _ h => h.1)
  have names i : Name_d M P (t i) := check_name_l M (check_range_l M Z) hb (ht i)
  refine ⟨t,ht,forces_countable_l ord Z enum onto cr_tree_total_m cr_tree_total_m_freeClosed
    ⟨t,fun _ => b⟩ names hb ne ?_⟩
  intro J' g' gb η vals
  obtain ⟨j,ck,full,inj⟩ := check_map_l ord Z g' gb
  let e : FullMap M (extension_l M Z P U P J') := ⟨j,inj,full⟩
  have same (i : Fin 5) : j (a i) = η.bound i := qval_unique_l (ck _ _ (ht i)) (vals i)
  have eq : η.bound = (fun i => [j w,j Y,j F,j T,j S].get i) :=
    funext (Fin.cases (same 0).symm (Fin.cases (same 1).symm (Fin.cases (same 2).symm
      (Fin.cases (same 3).symm (Fin.cases (same 4).symm (fun k => k.elim0))))))
  apply (cr_tree_total_sat_l (preserves_zf_l ord Z g') η).mpr
  rw [eq]
  exact generic_cover Z C ord hw slots c s alphabet dense hD comp m₀ m₁ t₀ t₁ g' e gb ck

end Coverage

end UltimateL.Sealing.FMW
