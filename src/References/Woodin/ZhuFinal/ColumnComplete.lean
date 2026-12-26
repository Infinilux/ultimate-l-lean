import ColumnChosen
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem column_complete {w R η Q T z f g d e A F G S x P B : M.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g)
    (zero : ∀ a, ¬ M.mem a z) (oη : M.IsOrdinal η) (xf : Fn0_d w w x)
    (dfn : Fn0_d w w d) (er : M.mem e R) (pQ : M.IsCartesianProduct I Q w η)
    (prod : M.IsCartesianProduct I A w Q) (fs : Fseq_space_d I w Q F)
    (words : ∀ q, M.mem q S ↔ M.mem q G ∧ Guard z f g d e q ∧ AllRows Z w Q T f g q)
    (orig : ∀ y, Fn0_d w w y → (Tp_projection_d I w w Q F T y ↔ M.mem y B))
    (edge : ∀ a b, M.mem a R → M.mem b R →
      (Rd_entry_d a b P ↔ ∃ c, GhCodePair w f g a b c ∧ M.mem c B))
    (hit : GhPackedPositiveColumn (M:=M) w R f g d P e x) :
    Tp_projection_d I w w A G S x := by
  obtain ⟨c,cr,ce,reqs⟩ := hit
  have ef := fn0_of_function_l K ((real.2 e).mp er)
  have cf := fn0_of_function_l K ((real.2 c).mp cr)
  obtain ⟨W,L,ws,lf,law⟩ := chosen_array Z real idx oη pQ fs er cr orig edge ce reqs
  obtain ⟨t,tf,tRead⟩ := gh_chart_row_branch_tape Z idx ws lf
  obtain ⟨q,fq,zip⟩ := td_zip_exists_l Z prod xf (fn0_of_function_l K tf)
  have sameTape {r k v} (h : GhChartTapeRead f g q r k v) :
      ∃ p, Rd_entry_d r p L ∧ Rd_entry_d k v p := by
    obtain ⟨n,l,a,nl,nr,nk,lm⟩ := h
    obtain ⟨a',v',_,nv,lm'⟩ := (zip n l).mp nl
    obtain rfl : v' = v := (kpair_injective_l M lm' lm).2
    obtain ⟨_,r',k',p,nr',nk',rp,kv⟩ := (tRead n v').mp nv
    obtain rfl := (fn0_function_l K idx.fst).1.2 n r' r nr' nr
    obtain rfl := (fn0_function_l K idx.snd).1.2 n k' k nk' nk
    exact ⟨p,rp,kv⟩
  have digit {r j p} (h : Cell f g q r j p) :
      ∃ y, Wanted w f g d e x c r y ∧ Rd_entry_d j p y := by
    obtain ⟨u,a,read,ua⟩ := h
    obtain ⟨b,rb,ju⟩ := sameTape read
    obtain ⟨_,y,want,least⟩ := (law r b).mp rb
    exact ⟨y,want,(least.1.2.2.2 j p).mpr ⟨u,a,ju,ua⟩⟩
  have root {j p} (cell : Cell f g q z j p) :
      ∃ y, GhCodePair w f g c e y ∧ Rd_entry_d j p y := by
    obtain ⟨y,want,jp⟩ := digit cell
    rcases want with ⟨_,pair⟩ | ⟨n,_,act,_⟩
    · exact ⟨y,pair,jp⟩
    · exact (zero n act.1.predecessor_mem).elim
  have rootdigits {j p} (cell : Cell f g q z j p) :
      ∃ v b, Rd_entry_d j v c ∧ Rd_entry_d j b e ∧ Rd_entry_d p v f ∧ Rd_entry_d p b g := by
    obtain ⟨y,pair,jp⟩ := root cell
    obtain ⟨jw,pw⟩ := pair.1.bound_l jp
    obtain ⟨v,vw,jv⟩ := cf.2.1 j jw
    obtain ⟨b,bw,jb⟩ := ef.2.1 j jw
    exact ⟨v,b,jv,jb,pair.2 j jw v vw b bw p pw jv jb jp⟩
  have guard : Guard z f g d e q := by
    constructor
    · intro j p b cell jb
      obtain ⟨_,b',_,jb',_,pb⟩ := rootdigits cell
      obtain rfl := (fn0_function_l K ef).1.2 j b' b jb' jb
      exact pb
    · rintro n r i k j p h l v b rn ni nk ⟨u,y,iu,uk⟩ hcell pcell ln lj lv hb
      have nw := (idx.fst.bound_l ni).1
      obtain ⟨k',_,ik',_,uk'⟩ := (zip i u).mp iu
      obtain rfl : k' = k := (kpair_injective_l M uk' uk).1
      have act : Active f g x r n := ⟨rn,i,k',ni,nk,ik'⟩
      obtain ⟨yp,wanted,jp⟩ := digit pcell
      rcases wanted with ⟨no,_⟩ | ⟨n',_,act',a,ar,pair⟩
      · exact (no ⟨n,nw,act⟩).elim
      · obtain rfl := rn.predecessor_eq Z.1 ((real.1.isOrdinal K).mem nw) act'.1
        obtain ⟨v',_,jv',_,hv',_⟩ := rootdigits hcell
        obtain rfl := (fn0_function_l K idx.fst).1.2 h v' b hv' hb
        obtain ⟨jw,pw⟩ := pair.1.bound_l jp
        obtain ⟨av,aw,jav⟩ := ar.1.2.1 j jw
        obtain ⟨l',_,ln',lj',lv'⟩ := (ar.2 j jw av aw).mp jav
        have pairaddr := idx.read l n j |>.mp ⟨ln,lj⟩
        obtain rfl := oc_pair_unique_l I Z ((idx.read l' n j).mp ⟨ln',lj'⟩).2.2 pairaddr.2.2
        -- d is the original real digit table.
        have eqv : av = v := by
          exact (fn0_function_l K dfn).1.2 l' av v lv' lv
        subst av
        exact pair.2 j jw v aw v' (cf.bound_l jv').2 p pw jav jv' jp
  have rows : AllRows Z w Q T f g q := by
    intro r rw n nw s sf covers
    obtain ⟨p,_,rp⟩ := lf.2.2 r rw
    obtain ⟨_,_,_,least⟩ := (law r p).mp rp
    apply least.1.2.1 s ((fs s).mpr ⟨n,nw,sf⟩)
    intro u us
    obtain ⟨k,v,uv⟩ := sf.1.1 u us
    obtain ⟨p',rp',kv⟩ := sameTape (covers k v ⟨u,uv,us⟩)
    obtain rfl := lf.1.2 r p' p rp' rp
    obtain ⟨u',u'v,u'p⟩ := kv
    exact kpair_unique_l M Z.1 u'v uv ▸ u'p
  have qb : Branch_d G S q := fun s sG sub =>
    (words s).mpr ⟨sG,guard_mono sub guard,fun r rw n nw a af covers =>
      rows r rw n nw a af (fun k v kv => tape_mono sub (covers k v kv))⟩
  exact (tp_zip_branch_l Z prod xf).mpr ⟨t,q,fn0_of_function_l K tf,fq,zip,qb⟩
#print axioms column_complete
end UltimateL.RouteCol
