import UltimateL_WoodinGHKWPrikryRows
import UltimateL_WoodinGHOrdinalGameSchedule

/-! The single-step and full finite-path rules for the actual Prikry
order. The path induction is inside the model and covers nonstandard
finite stems as well. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

theorem gh_kw_append_permitted {w S U F t s d B : M.Domain}
    (f : Fn0_d S U F) (row : Rd_entry_d s B F) (db : M.mem d B)
    (edge : Fseq_end_d J w t s d) : GhKWPermits Z S F s t := by
  obtain ⟨m,n,de⟩ := edge
  have full : Fseq_end_d J w t s d := ⟨m,n,de⟩
  refine ⟨full.subset_l J,?_⟩
  intro i a it absent h _ rh C hc
  rcases (full.entries_l J Z.1 de.prefix_sequence.2.2.2 i a).mp it with ins | ⟨rfl,rfl⟩
  · exact (absent ⟨a,ins⟩).elim
  · obtain rfl := rh.eq Z.1 de.prefix_restriction
    exact (fn0_function_l K f).1.2 _ _ _ row hc ▸ db

theorem gh_kw_restrict_two {h t r i n : M.Domain}
    (a : M.IsRestrictionOf J h t n) (b : M.IsRestrictionOf J r h i)
    (sub : M.MemberSubset i n) : M.IsRestrictionOf J r t i := by
  refine ⟨b.1,fun k x => (b.2 k x).trans ⟨fun ⟨ki,kx⟩ => ⟨ki,((a.2 k x).mp kx).2⟩,?_⟩⟩
  exact fun ⟨ki,kx⟩ => ⟨ki,(a.2 k x).mpr ⟨sub k ki,kx⟩⟩

theorem gh_kw_all_permitted {w D S U G s T : M.Domain}
    (hw : M.IsOmega w) (word : Fseq_space_d J w D S) (gf : Fn0_d S U G)
    (ss : M.mem s S) (start : M.mem s T)
    (step : ∀ h B d t, M.mem h T → Rd_entry_d h B G → M.mem d B →
      Fseq_end_d J w t h d → M.mem t T) :
    ∀ t, M.mem t S → GhKWPermits Z S G s t → M.mem t T := by
  obtain ⟨l,lw,fs⟩ := (word s).mp ss
  have sf := fn0_of_function_l K fs
  have ow := hw.isOrdinal K
  have lens {t n} (ft : Fn0_d n D t) (st : M.MemberSubset s t) : M.MemberSubset l n := by
    intro i il
    obtain ⟨v,_,p,pr,ps⟩ := sf.2.1 i il
    exact (ft.bound_l (show Rd_entry_d i v t from ⟨p,pr,st p ps⟩)).1
  have go : ∀ n, M.mem n w → ∀ t, Fn0_d n D t → GhKWPermits Z S G s t → M.mem t T := by
    apply hw.induction (fun n => ∀ t, Fn0_d n D t → GhKWPermits Z S G s t → M.mem t T)
    · obtainₛ W,read := ⟪n∈w | ∀ t, fn0_sat_l(n,D,t) → GhKWPermits(S,G,s,t) → t∈T⟫
      exact ⟨W,read⟩
    · intro n empty t ft st
      obtain rfl : l=n := Z.1.eq_of_same_members l n fun i => ⟨lens ft st.1 i,fun h => (empty i h).elim⟩
      exact gh_game_same_prefix Z ft sf ft st.1 (fun _ h => h) ▸ start
    · intro n nw ih m suc t ft st
      have lm := lens ft st.1
      by_cases above : M.mem n l
      · have eq : l=m := Z.1.eq_of_same_members l m fun j => ⟨lm j,fun jm => by
          rcases (suc j).mp jm with jn|same
          · exact (ow.mem lw).transitive n above j jn
          · exact (Z.1.eq_of_same_members j n same).symm ▸ above⟩
        subst m
        exact gh_game_same_prefix Z ft sf ft st.1 (fun _ h => h) ▸ start
      have ln : M.MemberSubset l n := fun j jl =>
        ((suc j).mp (lm j jl)).resolve_right (fun same => above ((Z.1.eq_of_same_members j n same) ▸ jl))
      have nm : M.MemberSubset n m := fun j jn => (suc j).mpr (.inl jn)
      let orig := fn0_function_l K ft
      obtain ⟨h,cut⟩ := ZF.exists_restriction Z J t n
      have fh := cut.isSetFunctionFromTo orig nm
      have hf := fn0_of_function_l K fh
      have ht := (ds_restrict_iff_l J fh orig.1).mp cut
      have sh := gh_game_prefix_sub Z ft sf hf st.1 ht ln
      have perm : GhKWPermits Z S G s h := by
        refine ⟨sh,fun i v iv absent k ks kr B kb => ?_⟩
        obtain ⟨in',it⟩ := (cut.2 i v).mp iv
        exact st.2 i v it absent k ks (gh_kw_restrict_two Z cut kr ((ow.mem nw).transitive.memberSubset in')) B kb
      obtain ⟨d,_,nd⟩ := ft.2.1 n suc.predecessor_mem
      have hs := (word h).mpr ⟨n,nw,fh⟩
      obtain ⟨B,_,hb⟩ := gf.2.1 h hs
      have good := st.2 n d nd (fun ⟨_,v⟩ => above (fs.input_mem_of_pairMember v)) h hs cut B hb
      obtain ⟨m',next',mw'⟩ := hw.1.2 n nw
      have mw := (Structure.SuccessorOf.eq Z.1 next' suc) ▸ mw'
      have edge : Fseq_end_d J w t h d := ⟨m,n,⟨⟨mw,(ow.mem mw),orig.1,orig.2.1⟩,nw,suc,
        ⟨nw,ow.mem nw,fh.1,fh.2.1⟩,cut,nd⟩⟩
      exact step h B d t (ih h hf perm) hb good edge
  intro t ts st
  obtain ⟨n,nw,ft⟩ := (word t).mp ts
  exact go n nw t (fn0_of_function_l K ft) st

#print axioms gh_kw_append_permitted
#print axioms gh_kw_all_permitted
end UltimateL.Intro.RankMarker
